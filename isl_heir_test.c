/*
 * Regression and performance test suite for FHE data layout relations
 * extracted from the HEIR compiler (https://github.com/google/heir,
 * benchmark/isl/relations.h and lib/Utils/Layout/).
 *
 * These relations represent diagonalized rectangular matrices with modular
 * wraparound and expanded/reordered sparse convolution filter and pooling
 * layouts mapped to (ciphertext, slot) indices.  The tests verify both
 * semantic correctness (known divs after compute_divs, exact dense-box
 * equality, exact occupied ciphertext counts, map equality, exact point
 * counts, and AST construction) and bounded ISL operation counts so
 * performance regressions fail quickly.
 */

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define CHECK(cond)                                                            \
	do {                                                                   \
		if (!(cond)) {                                                 \
			fprintf(stderr, "CHECK failed at %s:%d: %s\n",         \
				__FILE__, __LINE__, #cond);                    \
			exit(EXIT_FAILURE);                                    \
		}                                                              \
	} while (0)

#include <isl/aff.h>
#include <isl/ast.h>
#include <isl/ast_build.h>
#include <isl/constraint.h>
#include <isl/ctx.h>
#include <isl/ilp.h>
#include <isl/local_space.h>
#include <isl/map.h>
#include <isl/mat.h>
#include <isl/options.h>
#include <isl/point.h>
#include <isl/set.h>
#include <isl/space.h>
#include <isl/union_map.h>
#include <isl/val.h>

typedef struct {
	const char *name;
	const char *str;
	int is_set;
	int num_cts;
	int num_slots;
	int expected_dense;
	int expected_cts;
	long expected_count;
	unsigned long project_max_ops;
	int test_ast;
} HeirLayout;

static const HeirLayout kHeirLayouts[] = {
	{
		"Relation1",
		"{ [i0, i1, i2] -> [ct, slot] : ct = 0 and (357i0 + 84i1 + "
		"272i2 + slot) mod 714 = 0 and 0 <= i0 <= 1 and 0 <= i1 <= 16 "
		"and 0 <= i2 <= 20 and 0 <= slot <= 8191 }",
		0, 1, 8192, 1, 1, 8192, 50000, 0
	},
	{
		"Relation2",
		"{ [i0, i1, i2] -> [ct, slot] : (2048 + 98i0 - 100i1 - i2 + "
		"ct + 2048*floor((-98 - 98i0 + slot)/2048)) mod 4096 = 0 and "
		"0 <= i0 <= 15 and 0 <= i1 <= 21 and 0 <= i2 <= 1 and 0 <= ct "
		"<= 2047 and 0 <= slot <= 2146 and 2048*floor((-98 - 98i0 + "
		"slot)/2048) >= -3615 + slot and 2048*floor((-98 - 98i0 + "
		"slot)/2048) >= -2147 - 98i0 + i2 + slot and 2048*floor((-98 "
		"- 98i0 + slot)/2048) <= -2048 - 98i0 + slot and "
		"2048*floor((-98 - 98i0 + slot)/2048) <= -2048 - 98i0 + i2 + "
		"slot and 2048*floor((-98 - 98i0 + slot)/2048) <= -2048 + "
		"slot }",
		0, 2048, 4096, 0, 466, 45474, 50000, 0
	},
	{
		"Relation3",
		"{ [d0, d1, d2] -> [r0, r1] : exists (l0, l1 : -13*d0 + 21*d1 "
		"+ d2 - r0 + 1024*l1 = 0 and 0 <= d0 <= 47 and 0 <= d1 <= 47 "
		"and 0 <= d2 <= 8 and 0 <= r0 <= 1023 and 0 <= r1 <= 4095 and "
		"13*d0 - r1 + 1024*l0 + 1036 >= 0 and -13*d0 + r1 - 1024*l0 - "
		"1024 >= 0 and r1 - 1024*l0 - 1024 >= 0) }",
		0, 1024, 4096, 0, 1024, -1, 50000, 0
	},
	{
		"Layout4",
		"{ [i0, i1, i2] -> [ct, slot] : (2048 + 98i0 - 100i1 - i2 + "
		"ct + 2048*floor((-98 - 98i0 + slot)/2048)) mod 4096 = 0 and "
		"0 <= i0 <= 15 and 0 <= i1 <= 39 and 0 <= i2 <= 2 and 0 <= ct "
		"<= 2047 and 0 <= slot <= 4095 and 2048*floor((-98 - 98i0 + "
		"slot)/2048) >= -3615 + slot and 2048*floor((-98 - 98i0 + "
		"slot)/2048) >= -2147 - 98i0 + i2 + slot and 2048*floor((-98 "
		"- 98i0 + slot)/2048) <= -2048 - 98i0 + slot and "
		"2048*floor((-98 - 98i0 + slot)/2048) <= -2048 - 98i0 + i2 + "
		"slot and 2048*floor((-98 - 98i0 + slot)/2048) <= -2048 + "
		"slot }",
		0, 2048, 4096, 0, 1293, 188160, 50000, 0
	},
	{
		"Layout8",
		"{ [i0, i1, i2] -> [ct, slot] : exists (e0, e1, e2, e4: i2 = "
		"0 and 2048e4 = 98i0 - 98i1 + ct + slot - 2e2 and 0 <= i0 <= "
		"23 and 0 <= i1 <= 15 and 0 <= ct <= 2047 and 0 <= slot <= "
		"4095 and e1 <= 11 and e2 >= 49i0 and 0 <= e2 <= 1175 and e2 "
		"<= 48 + 49i0 and 2048*floor((872 + slot)/2048) >= slot - 2e0 "
		"+ 2e1 and slot - 2e0 <= 2048*floor((872 + slot)/2048) <= 1 + "
		"slot - 2e0 + 2e1 and 2048*floor((872 + slot)/2048) <= slot "
		"and -48 + 49slot - 98e0 + e2 <= 100352*floor((872 + "
		"slot)/2048) <= 49slot - 98e0 + e2 and 97slot - 196e0 + 98e1 "
		"+ 2e2 <= 198656*floor((872 + slot)/2048) <= 1 + 97slot - "
		"196e0 + 98e1 + 2e2) }",
		0, 2048, 4096, 0, 54, 37632, 50000, 1
	},
	{
		"Layout10",
		"{ [i0, i1, i2] -> [ct, slot] : exists (e1, e2: i0 = 0 and ct "
		"= 0 and 0 <= i1 <= 23 and 0 <= i2 <= 48 and 0 <= slot <= "
		"4095 and 2048*floor((-1 - 49i1 - i2)/2048) <= -873 - 49i1 - "
		"i2 and e2 <= 11 and 2048*floor((872 + slot)/2048) >= slot - "
		"2e1 + 2e2 and slot - 2e1 <= 2048*floor((872 + slot)/2048) <= "
		"1 + slot - 2e1 + 2e2 and 2048*floor((872 + slot)/2048) <= "
		"slot and 2000 + 49i1 + i2 + 49slot + 2048*floor((-1 - 49i1 - "
		"i2)/2048) - 98e1 <= 100352*floor((872 + slot)/2048) <= 2048 "
		"+ 49i1 + i2 + 49slot + 2048*floor((-1 - 49i1 - i2)/2048) - "
		"98e1 and 4096 + 98i1 + 2i2 + 97slot + 4096*floor((-1 - 49i1 "
		"- i2)/2048) - 196e1 + 98e2 <= 198656*floor((872 + slot)/2048) "
		"<= 4097 + 98i1 + 2i2 + 97slot + 4096*floor((-1 - 49i1 - "
		"i2)/2048) - 196e1 + 98e2) }",
		0, 1, 4096, 0, 1, 2352, 50000, 1
	},
	{
		"Layout13",
		"{ [i0, i1, i2] -> [ct, slot] : exists (e0, e1, e2, e4: "
		"2048e4 = 98i0 - 106i1 - i2 + ct + slot - 2e2 and 0 <= i0 <= "
		"23 and 0 <= i1 <= 15 and 0 <= i2 <= 8 and 0 <= ct <= 2047 "
		"and 0 <= slot <= 4095 and e1 <= 11 and e2 >= 49i0 and 0 <= "
		"e2 <= 1175 and e2 <= 48 + 49i0 and 98i0 - i2 <= 2e2 <= 105 + "
		"98i0 - i2 and 2048*floor((872 + slot)/2048) >= slot - 2e0 + "
		"2e1 and slot - 2e0 <= 2048*floor((872 + slot)/2048) <= 1 + "
		"slot - 2e0 + 2e1 and 2048*floor((872 + slot)/2048) <= slot "
		"and -48 + 49slot - 98e0 + e2 <= 100352*floor((872 + "
		"slot)/2048) <= 49slot - 98e0 + e2 and 97slot - 196e0 + 98e1 "
		"+ 2e2 <= 198656*floor((872 + slot)/2048) <= 1 + 97slot - "
		"196e0 + 98e1 + 2e2) }",
		0, 2048, 4096, 0, 1456, -1, 50000, 0
	},
	{
		"Layout17",
		"{ [i0, i1, i2] -> [ct, slot] : (49i0 - 57i1 - i2 + ct) mod "
		"2048 = 0 and 0 <= i0 <= 23 and 0 <= i1 <= 23 and 0 <= i2 <= "
		"8 and 0 <= ct <= 2047 and 0 <= slot <= 4095 and "
		"2048*floor((-49 - 49i0 + slot)/2048) >= -3223 + slot and "
		"2048*floor((-49 - 49i0 + slot)/2048) >= -2104 - 49i0 + i2 + "
		"slot and 2048*floor((-49 - 49i0 + slot)/2048) <= -2048 - "
		"49i0 + slot and 2048*floor((-49 - 49i0 + slot)/2048) <= "
		"-2048 - 49i0 + i2 + slot and 2048*floor((-49 - 49i0 + "
		"slot)/2048) <= -2048 + slot }",
		0, 2048, 4096, 0, 2048, -1, 50000, 0
	},
	{
		"Layout19",
		"{ [i0, i1, i2] -> [ct, slot] : exists (e0, e1, e2, e4: i2 = "
		"0 and 2048e4 = 50i0 - 49i1 + ct + slot - 2e2 and 0 <= i0 <= "
		"31 and 0 <= i1 <= 23 and 0 <= ct <= 1023 and 0 <= slot <= "
		"4095 and e1 <= 15 and e2 >= 25i0 and 0 <= e2 <= 799 and e2 "
		"<= 24 + 25i0 and 50i0 - 49i1 <= 2e2 <= 1175 + 50i0 - 49i1 "
		"and 1024*floor((224 + slot)/1024) >= slot - 2e0 + 2e1 and "
		"slot - 2e0 <= 1024*floor((224 + slot)/1024) <= 1 + slot - "
		"2e0 + 2e1 and 1024*floor((224 + slot)/1024) <= slot and -24 "
		"+ 25slot - 50e0 + e2 <= 25600*floor((224 + slot)/1024) <= "
		"25slot - 50e0 + e2 and 49slot - 100e0 + 50e1 + 2e2 <= "
		"50176*floor((224 + slot)/1024) <= 1 + 49slot - 100e0 + 50e1 "
		"+ 2e2) }",
		0, 1024, 4096, 0, 423, 38400, 400000, 1
	},
	{
		"Layout24",
		"{ [i0, i1, i2] -> [ct, slot] : exists (e0, e1, e2, e4: "
		"2048e4 = 50i0 - 57i1 - i2 + ct + slot - 2e2 and 0 <= i0 <= "
		"31 and 0 <= i1 <= 23 and 0 <= i2 <= 8 and 0 <= ct <= 1023 "
		"and 0 <= slot <= 4095 and e1 <= 15 and e2 >= 25i0 and 0 <= "
		"e2 <= 799 and e2 <= 24 + 25i0 and 50i0 - i2 <= 2e2 <= 56 + "
		"50i0 - i2 and 1024*floor((224 + slot)/1024) >= slot - 2e0 + "
		"2e1 and slot - 2e0 <= 1024*floor((224 + slot)/1024) <= 1 + "
		"slot - 2e0 + 2e1 and 1024*floor((224 + slot)/1024) <= slot "
		"and -24 + 25slot - 50e0 + e2 <= 25600*floor((224 + "
		"slot)/1024) <= 25slot - 50e0 + e2 and 49slot - 100e0 + 50e1 "
		"+ 2e2 <= 50176*floor((224 + slot)/1024) <= 1 + 49slot - "
		"100e0 + 50e1 + 2e2) }",
		0, 1024, 4096, 0, 1024, -1, 50000, 0
	},
	{
		"Layout27",
		"{ [i0, i1, i2] -> [ct, slot] : (1024 + 25i0 - 33i1 - i2 + ct "
		"+ 1024*floor((-25 - 25i0 + slot)/1024)) mod 2048 = 0 and 0 "
		"<= i0 <= 31 and 0 <= i1 <= 31 and 0 <= i2 <= 8 and 0 <= ct "
		"<= 1023 and 0 <= slot <= 4095 and 1024*floor((-25 - 25i0 + "
		"slot)/1024) >= -1823 + slot and 1024*floor((-25 - 25i0 + "
		"slot)/1024) >= -1056 - 25i0 + i2 + slot and 1024*floor((-25 "
		"- 25i0 + slot)/1024) <= -1024 - 25i0 + slot and "
		"1024*floor((-25 - 25i0 + slot)/1024) <= -1024 - 25i0 + i2 + "
		"slot and 1024*floor((-25 - 25i0 + slot)/1024) <= -1024 + "
		"slot }",
		0, 1024, 4096, 0, 1024, -1, 50000, 0
	},
	{
		"Layout29",
		"{ [i0, i1, i2] -> [ct, slot] : exists (e0, e1, e2, e4: i2 = "
		"0 and 1024e4 = 26i0 - 25i1 + ct + slot - 2e2 and 0 <= i0 <= "
		"47 and 0 <= i1 <= 31 and 0 <= ct <= 1023 and 0 <= slot <= "
		"4095 and e1 <= 23 and e2 >= 13i0 and 0 <= e2 <= 623 and e2 "
		"<= 12 + 13i0 and 26i0 - 25i1 <= 2e2 <= 799 + 26i0 - 25i1 and "
		"1024*floor((400 + slot)/1024) >= slot - 2e0 + 2e1 and slot - "
		"2e0 <= 1024*floor((400 + slot)/1024) <= 1 + slot - 2e0 + 2e1 "
		"and 1024*floor((400 + slot)/1024) <= slot and -12 + 13slot - "
		"26e0 + e2 <= 13312*floor((400 + slot)/1024) <= 13slot - 26e0 "
		"+ e2 and 25slot - 52e0 + 26e1 + 2e2 <= 25600*floor((400 + "
		"slot)/1024) <= 1 + 25slot - 52e0 + 26e1 + 2e2) }",
		0, 1024, 4096, 0, 808, -1, 50000, 1
	},
	{
		"Layout34",
		"{ [i0, i1, i2] -> [ct, slot] : exists (e0, e1, e2, e4: "
		"2048e4 = 26i0 - 33i1 - i2 + ct + slot - 2e2 and 0 <= i0 <= "
		"47 and 0 <= i1 <= 31 and 0 <= i2 <= 8 and 0 <= ct <= 1023 "
		"and 0 <= slot <= 4095 and e1 <= 23 and e2 >= 13i0 and 0 <= "
		"e2 <= 623 and e2 <= 12 + 13i0 and 26i0 - i2 <= 2e2 <= 32 + "
		"26i0 - i2 and 1024*floor((400 + slot)/1024) >= slot - 2e0 + "
		"2e1 and slot - 2e0 <= 1024*floor((400 + slot)/1024) <= 1 + "
		"slot - 2e0 + 2e1 and 1024*floor((400 + slot)/1024) <= slot "
		"and -12 + 13slot - 26e0 + e2 <= 13312*floor((400 + "
		"slot)/1024) <= 13slot - 26e0 + e2 and 25slot - 52e0 + 26e1 + "
		"2e2 <= 25600*floor((400 + slot)/1024) <= 1 + 25slot - 52e0 + "
		"26e1 + 2e2) }",
		0, 1024, 4096, 0, 1024, -1, 50000, 0
	},
	{
		"Layout37",
		"{ [i0, i1, i2] -> [ct, slot] : (13i0 - 21i1 - i2 + ct) mod "
		"1024 = 0 and 0 <= i0 <= 47 and 0 <= i1 <= 47 and 0 <= i2 <= "
		"8 and 0 <= ct <= 1023 and 0 <= slot <= 4095 and "
		"1024*floor((-13 - 13i0 + slot)/1024) >= -1647 + slot and "
		"1024*floor((-13 - 13i0 + slot)/1024) >= -1044 - 13i0 + i2 + "
		"slot and 1024*floor((-13 - 13i0 + slot)/1024) <= -1024 - "
		"13i0 + slot and 1024*floor((-13 - 13i0 + slot)/1024) <= "
		"-1024 - 13i0 + i2 + slot and 1024*floor((-13 - 13i0 + "
		"slot)/1024) <= -1024 + slot }",
		0, 1024, 4096, 0, 1024, -1, 50000, 0
	},
	{
		"Layout39",
		"{ [i0, i1, i2] -> [ct, slot] : (i0 - 13i1 - i2 + ct) mod 64 "
		"= 0 and (-13i1 - i2 + ct + slot) mod 1024 = 0 and 0 <= i0 <= "
		"47 and 0 <= i1 <= 47 and 0 <= i2 <= 12 and 0 <= ct <= 63 and "
		"0 <= slot <= 4095 }",
		0, 64, 4096, 0, 64, -1, 50000, 0
	},
	{
		"LayoutPooling1",
		"{ [i0, i1, i2, i3] -> [ct, slot] : exists (e0, e1, e2, e3, "
		"e4, e5: 2048e4 = -i0 - 784i1 - 28i2 - i3 + ct + 2e0 - 56e1 - "
		"2e2 + 28e3 and 8192e5 = -784i1 - 28i2 - i3 + ct + slot - "
		"56e1 - 2e2 and 0 <= i0 <= 3 and 0 <= i1 <= 5 and 0 <= i2 <= "
		"1 and 0 <= i3 <= 1 and 0 <= ct <= 2047 and 0 <= slot <= 8191 "
		"and i0 <= 2e0 <= 27 + i0 and 0 <= e1 <= 13 and 0 <= e2 <= 13 "
		"and -1 - i0 + 2e0 <= 2e2 <= -i0 + 2e0 and 0 <= e3 <= 27 and "
		"-1 + i0 + 4e1 <= 2e3 <= i0 + 4e1) }",
		0, 2048, 8192, 0, 54, -1, 50000, 0
	},
	{
		"NestedFloor",
		"{ [i0, i1, i2] -> [ct, slot] : i0 = 0 and ct = 0 and 0 <= i1 "
		"<= 23 and 4 <= i2 <= 54 and 0 <= slot <= 8191 and "
		"2048*floor((824 + slot)/2048) <= slot and 2*floor((-47 + "
		"51i1 + i2 + 51slot + 8*floor((3 - 51i1 - i2)/2048))/102) <= "
		"-19 + slot - 40*floor((3 - 51i1 - i2)/2048) and "
		"102*floor((-47 + 51i1 + i2 + 51slot + 8*floor((3 - 51i1 - "
		"i2)/2048))/102) <= -98 + 51i1 + i2 + 51slot + 8*floor((3 - "
		"51i1 - i2)/2048) and -1947 - 102i1 - 2i2 + slot - "
		"2048*floor((824 + slot)/2048) - 2056*floor((3 - 51i1 - "
		"i2)/2048) + 102*floor((-47 + 51i1 + i2 + 51slot + "
		"8*floor((3 - 51i1 - i2)/2048))/102) <= 102*floor((slot)/2) "
		"<= -1946 - 102i1 - 2i2 + slot - 2048*floor((824 + "
		"slot)/2048) - 2056*floor((3 - 51i1 - i2)/2048) + "
		"102*floor((-47 + 51i1 + i2 + 51slot + 8*floor((3 - 51i1 - "
		"i2)/2048))/102) }",
		0, 1, 8192, 0, 1, 4896, 50000, 1
	},
	{
		"NestedFloorUnequal",
		"{ [i0, i1, i2] -> [ct, slot] : i0 = 0 and ct = 0 and 0 <= i1 "
		"<= 22 and 4 <= i2 <= 54 and 0 <= slot <= 8191 and "
		"2048*floor((824 + slot)/2048) <= slot and 2*floor((-47 + "
		"51i1 + i2 + 51slot + 8*floor((3 - 51i1 - i2)/2048))/102) <= "
		"-19 + slot - 40*floor((3 - 51i1 - i2)/2048) and "
		"102*floor((-47 + 51i1 + i2 + 51slot + 8*floor((3 - 51i1 - "
		"i2)/2048))/102) <= -98 + 51i1 + i2 + 51slot + 8*floor((3 - "
		"51i1 - i2)/2048) and -1947 - 102i1 - 2i2 + slot - "
		"2048*floor((824 + slot)/2048) - 2056*floor((3 - 51i1 - "
		"i2)/2048) + 102*floor((-47 + 51i1 + i2 + 51slot + "
		"8*floor((3 - 51i1 - i2)/2048))/102) <= 102*floor((slot)/2) "
		"<= -1946 - 102i1 - 2i2 + slot - 2048*floor((824 + "
		"slot)/2048) - 2056*floor((3 - 51i1 - i2)/2048) + "
		"102*floor((-47 + 51i1 + i2 + 51slot + 8*floor((3 - 51i1 - "
		"i2)/2048))/102) }",
		0, 1, 8192, 0, 1, 4692, 50000, 1
	},
	{
		"LolaLayout2",
		"{ [i0, i1, i2, i3] -> [ct, slot] : exists (e1, e2, e3, e4, "
		"e5: i0 = 0 and ct = 0 and 0 <= i1 <= 7 and 0 <= i2 <= 13 and "
		"0 <= i3 <= 13 and 0 <= slot <= 1567 and 2048*floor((-1 - "
		"196i1 - 14i2 - i3)/2048) <= -481 - 196i1 - 14i2 - i3 and 0 "
		"<= e1 <= 13 and 2035 + 196i1 + 14i2 + i3 + 196slot + "
		"2048*floor((-1 - 196i1 - 14i2 - i3)/2048) - 14e1 <= 392e2 <= "
		"2048 + 196i1 + 14i2 + i3 + 196slot + 2048*floor((-1 - 196i1 "
		"- 14i2 - i3)/2048) - 14e1 and -3 - slot + 2e2 <= 4e3 <= "
		"-slot + 2e2 and -1 - slot + 4e1 + 2e2 - 4e3 <= 2e4 <= -slot "
		"+ 4e1 + 2e2 - 4e3 and -3 - slot + 2e2 <= 4e5 <= -slot + 2e2 "
		"and -4097 - 392i1 - 28i2 - 2i3 - 391slot - 4096*floor((-1 - "
		"196i1 - 14i2 - i3)/2048) + 28e1 + 784e2 - 28e4 <= 784e5 <= "
		"-4096 - 392i1 - 28i2 - 2i3 - 391slot - 4096*floor((-1 - "
		"196i1 - 14i2 - i3)/2048) + 28e1 + 784e2 - 28e4) }",
		0, 1, 2048, 0, 1, 1568, 50000, 0
	},
	{
		"LolaLayout12",
		"{ [i0, i1] -> [ct, slot] : exists (e0, e1, e2, e3, e4, e5, "
		"e6: 2048e6 = -i0 + slot + 128e5 and 0 <= i0 <= 99 and 0 <= "
		"i1 <= 1567 and 0 <= ct <= 127 and 0 <= slot <= 2047 and 0 <= "
		"e0 <= 13 and 128e5 >= -1567 + i0 + ct and 128e5 >= i0 + ct - "
		"2e1 + 4e2 and 128e5 >= i0 + ct - 2e1 + 4e4 and i0 + ct - 4e0 "
		"- 2e1 + 4e2 + 2e3 <= 128e5 <= 1 + i0 + ct - 4e0 - 2e1 + 4e2 "
		"+ 2e3 and 128e5 <= 3 + i0 + ct - 2e1 + 4e4 and 128e5 <= 3 + "
		"i0 + ct - 2e1 + 4e2 and 128e5 <= i0 + ct and -13 + 196i0 + "
		"i1 + 196ct - 14e0 - 392e1 <= 25088e5 <= 196i0 + i1 + 196ct - "
		"14e0 - 392e1 and 391i0 + 2i1 + 391ct - 28e0 - 784e1 + 28e3 + "
		"784e4 <= 50048e5 <= 1 + 391i0 + 2i1 + 391ct - 28e0 - 784e1 + "
		"28e3 + 784e4) }",
		0, 128, 2048, 0, 128, 156800, 50000, 0
	},
	{
		"LolaGapFilter",
		"{ [i0, i1, i2, i3] -> [ct, slot] : exists (e1, e2, e3, e4, "
		"e5, e6: i1 = 0 and 1024e5 = -i0 - 28i2 - i3 + ct + "
		"784*floor((i0)/4) + 2e1 - 56e2 - 2e3 + 28e4 and 2048e6 = i0 "
		"+ slot - 784*floor((i0)/4) - 2e1 - 28e4 and 0 <= i0 <= 7 and "
		"0 <= i2 <= 1 and 0 <= i3 <= 1 and 0 <= ct <= 1023 and 0 <= "
		"slot <= 2047 and i0 <= 2e1 <= 27 + i0 and 0 <= e2 <= 13 and "
		"0 <= e3 <= 13 and -1 - i0 + 2e1 <= 2e3 <= -i0 + 2e1 and 0 <= "
		"e4 <= 27 and -1 + i0 - 4*floor((i0)/4) + 4e2 <= 2e4 <= i0 - "
		"4*floor((i0)/4) + 4e2) }",
		0, 1024, 2048, 0, 18, 6272, 50000, 0
	},
	{
		"DscnnRemap4",
		"{ [i0, i1] -> [ct, slot] : exists (e1, e2, e3, e4, e5, e6: "
		"i0 = 0 and ct = 0 and 0 <= i1 <= 16383 and 0 <= slot <= "
		"16383 and 8192*floor((192 + i1)/8192) <= i1 and 0 <= e1 <= 1 "
		"and 8192e1 <= 192 + i1 and 0 <= e2 <= 24 and 2e3 >= i1 and "
		"-3 - i1 + 2e3 <= 4e4 <= -i1 + 2e3 and -1 - i1 + 4e2 + 2e3 - "
		"4e4 <= 2e5 <= -i1 + 4e2 + 2e3 - 4e4 and -3 - i1 + 2e3 <= 4e6 "
		"<= -i1 + 2e3 and 8192*floor((192 + slot)/8192) >= -4 + "
		"125i1 + slot - 8192*floor((192 + i1)/8192) + 8192e1 - 5e2 - "
		"250e3 and 8192*floor((192 + slot)/8192) <= slot and "
		"8192*floor((192 + slot)/8192) <= 125i1 + slot - "
		"8192*floor((192 + i1)/8192) + 8192e1 - 5e2 - 250e3 and "
		"249i1 + 2slot - 8192*floor((192 + i1)/8192) + 16384e1 - "
		"10e2 - 500e3 + 10e5 + 500e6 <= 16384*floor((192 + "
		"slot)/8192) <= 1 + 249i1 + 2slot - 8192*floor((192 + "
		"i1)/8192) + 16384e1 - 10e2 - 500e3 + 10e5 + 500e6) }",
		0, 1, 16384, 0, 1, 32000, 50000, 0
	},
	{
		"ConvDenseCheckImageSet",
		"{ [i0, i1] : exists (e0, e1, e2, e3: 0 <= i0 <= 2047 and 0 "
		"<= i1 <= 4095 and 2048e0 <= -2048 + i1 and 0 <= e1 <= 63 and "
		"0 <= e2 <= 63 and -2077 + i1 - 2048e0 <= 30e2 <= -2048 + i1 "
		"- 2048e0 and -2 + i0 - 32e1 + 30e2 <= 2048e3 <= i0 - 32e1 + "
		"30e2) }",
		1, 2048, 4096, 0, -1, -1, 0, 0
	},
};

static const int kNumLayouts =
	(int)(sizeof(kHeirLayouts) / sizeof(kHeirLayouts[0]));

/* Roundtrip through constraint matrices to match HEIR's MLIR IntegerRelation
 * to isl_basic_map conversion (which supplies constraints without explicit
 * div definitions).
 */
static __isl_give isl_basic_map *roundtrip_via_matrices(
	__isl_take isl_basic_map *bmap)
{
	isl_mat *eq = isl_basic_map_equalities_matrix(
		bmap, isl_dim_in, isl_dim_out, isl_dim_div, isl_dim_param,
		isl_dim_cst);
	isl_mat *ineq = isl_basic_map_inequalities_matrix(
		bmap, isl_dim_in, isl_dim_out, isl_dim_div, isl_dim_param,
		isl_dim_cst);
	isl_space *space = isl_basic_map_get_space(bmap);
	isl_basic_map_free(bmap);
	return isl_basic_map_from_constraint_matrices(
		space, eq, ineq, isl_dim_in, isl_dim_out, isl_dim_div,
		isl_dim_param, isl_dim_cst);
}

static isl_stat check_bset_divs_known(__isl_take isl_basic_set *bset,
	void *user)
{
	int *all_known = (int *)user;
	int i;
	isl_size n_div = isl_basic_set_dim(bset, isl_dim_div);

	CHECK(n_div >= 0);
	for (i = 0; i < n_div; ++i) {
		isl_aff *div = isl_basic_set_get_div(bset, i);
		if (!div) {
			*all_known = 0;
			isl_ctx_reset_error(isl_basic_set_get_ctx(bset));
		} else {
			isl_aff_free(div);
		}
	}
	isl_basic_set_free(bset);
	return isl_stat_ok;
}

static isl_stat check_bmap_divs_known(__isl_take isl_basic_map *bmap,
	void *user)
{
	return check_bset_divs_known(isl_basic_map_wrap(bmap), user);
}

static isl_stat count_point_cb(__isl_take isl_point *pnt, void *user)
{
	int *cnt = (int *)user;
	(*cnt)++;
	isl_point_free(pnt);
	return isl_stat_ok;
}

static void test_compute_divs(void)
{
	int i;

	for (i = 0; i < kNumLayouts; ++i) {
		isl_ctx *ctx = isl_ctx_alloc();
		int all_known = 1;

		isl_options_set_on_error(ctx, ISL_ON_ERROR_ABORT);
		if (kHeirLayouts[i].is_set) {
			isl_basic_set *bs = isl_basic_set_read_from_str(
				ctx, kHeirLayouts[i].str);
			isl_set *orig = isl_set_from_basic_set(
				isl_basic_set_copy(bs));
			isl_set *cd;

			isl_ctx_set_max_operations(ctx, 60000);
			isl_ctx_reset_operations(ctx);
			cd = isl_set_compute_divs(isl_set_from_basic_set(bs));
			CHECK(cd != NULL);
			CHECK(isl_ctx_last_error(ctx) == isl_error_none);
			isl_ctx_set_max_operations(ctx, 0);

			isl_set_foreach_basic_set(cd, check_bset_divs_known,
						  &all_known);
			CHECK(all_known == 1);
			CHECK(isl_set_is_empty(cd) == isl_bool_false);

			/* Spot-check 1D slices against the original set. */
			{
				int x0;
				for (x0 = 0; x0 < kHeirLayouts[i].num_cts;
				     x0 += 257) {
					isl_set *a = isl_set_fix_si(
						isl_set_copy(orig),
						isl_dim_set, 0, x0);
					isl_set *b = isl_set_fix_si(
						isl_set_copy(cd),
						isl_dim_set, 0, x0);
					CHECK(isl_set_is_equal(a, b) ==
					      isl_bool_true);
					isl_set_free(a);
					isl_set_free(b);
				}
			}
			isl_set_free(orig);
			isl_set_free(cd);
		} else {
			isl_basic_map *bm0 = isl_basic_map_read_from_str(
				ctx, kHeirLayouts[i].str);
			isl_map *orig = isl_map_from_basic_map(
				isl_basic_map_copy(bm0));
			isl_basic_map *bm = roundtrip_via_matrices(bm0);
			isl_map *cd;

			isl_ctx_set_max_operations(ctx, 60000);
			isl_ctx_reset_operations(ctx);
			cd = isl_map_compute_divs(isl_map_from_basic_map(bm));
			CHECK(cd != NULL);
			CHECK(isl_ctx_last_error(ctx) == isl_error_none);
			isl_ctx_set_max_operations(ctx, 0);

			isl_map_foreach_basic_map(cd, check_bmap_divs_known,
						  &all_known);
			CHECK(all_known == 1);
			CHECK(isl_map_is_empty(cd) == isl_bool_false);

			/* Spot-check fixed-domain slices against original. */
			{
				isl_size n_in = isl_map_dim(cd, isl_dim_in);
				isl_set *dom = isl_map_domain(isl_map_copy(cd));
				int s, d;
				int lo[8], hi[8];

				CHECK(n_in > 0 && n_in <= 8);
				for (d = 0; d < n_in; ++d) {
					isl_val *vmin = isl_pw_aff_min_val(
						isl_set_dim_min(
							isl_set_copy(dom), d));
					isl_val *vmax = isl_pw_aff_max_val(
						isl_set_dim_max(
							isl_set_copy(dom), d));
					lo[d] = (int)isl_val_get_num_si(vmin);
					hi[d] = (int)isl_val_get_num_si(vmax);
					isl_val_free(vmin);
					isl_val_free(vmax);
				}
				isl_set_free(dom);

				for (s = 0; s < 5; ++s) {
					isl_map *a = isl_map_copy(orig);
					isl_map *b = isl_map_copy(cd);
					for (d = 0; d < n_in; ++d) {
						int span = hi[d] - lo[d] + 1;
						int v = (s == 0) ? lo[d]
							: (s == 1) ? hi[d]
							: lo[d] +
							  ((s * 7 + d * 3) %
							   span);
						a = isl_map_fix_si(a,
							isl_dim_in, d, v);
						b = isl_map_fix_si(b,
							isl_dim_in, d, v);
					}
					CHECK(isl_map_is_equal(a, b) ==
					      isl_bool_true);
					isl_map_free(a);
					isl_map_free(b);
				}
			}

			isl_map_free(orig);
			isl_map_free(cd);
		}
		isl_ctx_free(ctx);
	}
	printf("compute_divs\n");
}

static void test_dense_box_check(void)
{
	int i;

	for (i = 0; i < kNumLayouts; ++i) {
		isl_ctx *ctx = isl_ctx_alloc();
		isl_set *img, *box;
		isl_bool eq;

		isl_options_set_on_error(ctx, ISL_ON_ERROR_ABORT);
		if (kHeirLayouts[i].is_set) {
			img = isl_set_from_basic_set(
				isl_basic_set_read_from_str(
					ctx, kHeirLayouts[i].str));
		} else {
			isl_basic_map *bm = roundtrip_via_matrices(
				isl_basic_map_read_from_str(
					ctx, kHeirLayouts[i].str));
			img = isl_set_from_basic_set(isl_basic_map_range(bm));
		}

		box = isl_set_universe(isl_set_get_space(img));
		box = isl_set_lower_bound_val(box, isl_dim_set, 0,
			isl_val_int_from_si(ctx, 0));
		box = isl_set_upper_bound_val(box, isl_dim_set, 0,
			isl_val_int_from_si(ctx, kHeirLayouts[i].num_cts - 1));
		box = isl_set_lower_bound_val(box, isl_dim_set, 1,
			isl_val_int_from_si(ctx, 0));
		box = isl_set_upper_bound_val(box, isl_dim_set, 1,
			isl_val_int_from_si(ctx,
					    kHeirLayouts[i].num_slots - 1));

		isl_ctx_set_max_operations(ctx, 50000);
		isl_ctx_reset_operations(ctx);
		eq = isl_set_is_equal(img, box);
		CHECK(isl_ctx_last_error(ctx) == isl_error_none);
		CHECK(eq == (kHeirLayouts[i].expected_dense ? isl_bool_true
							    : isl_bool_false));

		isl_set_free(img);
		isl_set_free(box);
		isl_ctx_free(ctx);
	}
	printf("dense_box_check\n");
}

static void test_project_out_cts(void)
{
	int i;

	for (i = 0; i < kNumLayouts; ++i) {
		isl_ctx *ctx;
		isl_basic_map *bm;
		isl_set *ct_set;
		int cnt = 0;
		isl_stat r;

		if (kHeirLayouts[i].is_set)
			continue;

		ctx = isl_ctx_alloc();
		isl_options_set_on_error(ctx, ISL_ON_ERROR_ABORT);
		bm = roundtrip_via_matrices(
			isl_basic_map_read_from_str(ctx, kHeirLayouts[i].str));

		isl_ctx_set_max_operations(ctx,
					   kHeirLayouts[i].project_max_ops);
		isl_ctx_reset_operations(ctx);
		ct_set = isl_set_from_basic_set(isl_basic_map_range(bm));
		ct_set = isl_set_project_out(ct_set, isl_dim_set, 1, 1);
		r = isl_set_foreach_point(ct_set, count_point_cb, &cnt);
		CHECK(r == isl_stat_ok);
		CHECK(isl_ctx_last_error(ctx) == isl_error_none);
		if (cnt != kHeirLayouts[i].expected_cts) {
			fprintf(stderr, "project_out_cts mismatch on %s: "
				"got %d, expected %d\n",
				kHeirLayouts[i].name, cnt,
				kHeirLayouts[i].expected_cts);
			exit(EXIT_FAILURE);
		}

		isl_set_free(ct_set);
		isl_ctx_free(ctx);
	}
	printf("project_out_cts\n");
}

static void test_map_equality(void)
{
	int i;
	const char *nf1 = NULL, *nf2 = NULL;

	for (i = 0; i < kNumLayouts; ++i) {
		isl_ctx *ctx;
		isl_basic_map *bm1, *bm2;
		isl_map *m1, *m2;
		isl_bool eq;

		if (kHeirLayouts[i].is_set)
			continue;
		if (strcmp(kHeirLayouts[i].name, "NestedFloor") == 0)
			nf1 = kHeirLayouts[i].str;
		if (strcmp(kHeirLayouts[i].name, "NestedFloorUnequal") == 0)
			nf2 = kHeirLayouts[i].str;

		ctx = isl_ctx_alloc();
		isl_options_set_on_error(ctx, ISL_ON_ERROR_ABORT);
		bm1 = roundtrip_via_matrices(
			isl_basic_map_read_from_str(ctx, kHeirLayouts[i].str));
		bm2 = isl_basic_map_remove_redundancies(
			isl_basic_map_detect_equalities(
				isl_basic_map_copy(bm1)));
		bm2 = roundtrip_via_matrices(bm2);
		m1 = isl_map_from_basic_map(bm1);
		m2 = isl_map_from_basic_map(bm2);

		isl_ctx_set_max_operations(ctx, 60000);
		isl_ctx_reset_operations(ctx);
		eq = isl_map_is_equal(m1, m2);
		CHECK(isl_ctx_last_error(ctx) == isl_error_none);
		CHECK(eq == isl_bool_true);

		isl_map_free(m1);
		isl_map_free(m2);
		isl_ctx_free(ctx);
	}

	/* Negative equality check: NestedFloor != NestedFloorUnequal. */
	CHECK(nf1 != NULL && nf2 != NULL);
	{
		isl_ctx *ctx = isl_ctx_alloc();
		isl_map *m1 = isl_map_from_basic_map(roundtrip_via_matrices(
			isl_basic_map_read_from_str(ctx, nf1)));
		isl_map *m2 = isl_map_from_basic_map(roundtrip_via_matrices(
			isl_basic_map_read_from_str(ctx, nf2)));
		isl_options_set_on_error(ctx, ISL_ON_ERROR_ABORT);
		isl_ctx_set_max_operations(ctx, 50000);
		isl_ctx_reset_operations(ctx);
		CHECK(isl_map_is_equal(m1, m2) == isl_bool_false);
		isl_map_free(m1);
		isl_map_free(m2);
		isl_ctx_free(ctx);
	}
	printf("map_equality\n");
}

static void test_count_val(void)
{
	int i;

	for (i = 0; i < kNumLayouts; ++i) {
		isl_ctx *ctx;
		isl_basic_map *bm;
		isl_set *wrapped;
		isl_val *card;

		if (kHeirLayouts[i].is_set ||
		    kHeirLayouts[i].expected_count < 0)
			continue;

		ctx = isl_ctx_alloc();
		isl_options_set_on_error(ctx, ISL_ON_ERROR_ABORT);
		bm = roundtrip_via_matrices(
			isl_basic_map_read_from_str(ctx, kHeirLayouts[i].str));

		isl_ctx_set_max_operations(ctx, 60000);
		isl_ctx_reset_operations(ctx);
		wrapped = isl_set_from_basic_set(isl_basic_map_wrap(bm));
		card = isl_set_count_val(wrapped);
		CHECK(card != NULL);
		CHECK(isl_ctx_last_error(ctx) == isl_error_none);
		CHECK(isl_val_get_num_si(card) ==
		      kHeirLayouts[i].expected_count);

		isl_val_free(card);
		isl_set_free(wrapped);
		isl_ctx_free(ctx);
	}
	printf("count_val\n");
}

static __isl_give isl_union_map *create_heir_schedule(__isl_keep isl_map *map)
{
	unsigned i;
	unsigned num_in = (unsigned)isl_map_dim(map, isl_dim_in);
	unsigned num_out = (unsigned)isl_map_dim(map, isl_dim_out);
	isl_map *sched = isl_map_copy(map);

	sched = isl_map_insert_dims(sched, isl_dim_in, num_in, num_out);
	for (i = 0; i < num_out; ++i) {
		isl_constraint *c = isl_constraint_alloc_equality(
			isl_local_space_from_space(isl_map_get_space(sched)));
		c = isl_constraint_set_coefficient_si(c, isl_dim_out, i, 1);
		c = isl_constraint_set_coefficient_si(c, isl_dim_in,
						      num_in + i, -1);
		sched = isl_map_add_constraint(sched, c);
	}
	sched = isl_map_set_tuple_name(sched, isl_dim_in, "S");
	return isl_union_map_from_map(sched);
}

static void test_ast_build(void)
{
	int i;

	for (i = 0; i < kNumLayouts; ++i) {
		isl_ctx *ctx;
		isl_basic_map *bm;
		isl_map *map;
		isl_union_map *sched, *options;
		isl_set *context;
		isl_ast_build *build;
		isl_ast_node *node;

		if (!kHeirLayouts[i].test_ast)
			continue;

		ctx = isl_ctx_alloc();
		isl_options_set_on_error(ctx, ISL_ON_ERROR_ABORT);
		bm = roundtrip_via_matrices(
			isl_basic_map_read_from_str(ctx, kHeirLayouts[i].str));

		isl_ctx_set_max_operations(ctx, 250000);
		isl_ctx_reset_operations(ctx);
		map = isl_map_from_basic_map(bm);
		map = isl_map_compute_divs(map);
		map = isl_map_detect_equalities(map);
		map = isl_map_remove_redundancies(map);
		map = isl_map_coalesce(map);

		sched = create_heir_schedule(map);
		isl_map_free(map);
		sched = isl_union_map_detect_equalities(sched);
		sched = isl_union_map_coalesce(sched);

		context = isl_set_universe(isl_space_params_alloc(ctx, 0));
		options = isl_union_map_empty(isl_space_params_alloc(ctx, 0));

		isl_options_set_ast_build_atomic_upper_bound(ctx, 1);
		isl_options_set_ast_build_detect_min_max(ctx, 0);
		isl_options_set_ast_build_prefer_pdiv(ctx, 1);
		isl_options_set_ast_build_separation_bounds(
			ctx, ISL_AST_BUILD_SEPARATION_BOUNDS_IMPLICIT);
		isl_options_set_ast_build_group_coscheduled(ctx, 0);
		isl_options_set_ast_build_scale_strides(ctx, 1);
		isl_options_set_ast_build_exploit_nested_bounds(ctx, 1);

		build = isl_ast_build_from_context(context);
		build = isl_ast_build_set_options(build, options);
		node = isl_ast_build_node_from_schedule_map(build, sched);
		CHECK(node != NULL);
		CHECK(isl_ctx_last_error(ctx) == isl_error_none);

		isl_ast_node_free(node);
		isl_ast_build_free(build);
		isl_ctx_free(ctx);
	}
	printf("ast_build\n");
}

int main(void)
{
	test_compute_divs();
	test_dense_box_check();
	test_project_out_cts();
	test_map_equality();
	test_count_val();
	test_ast_build();
	return 0;
}
