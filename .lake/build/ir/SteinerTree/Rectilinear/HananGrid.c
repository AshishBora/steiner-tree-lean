// Lean compiler output
// Module: SteinerTree.Rectilinear.HananGrid
// Imports: Init SteinerTree.Rectilinear.Metric
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_leftEdges_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_minList___boxed(lean_object*, lean_object*);
lean_object* l_instBEqOfDecidableEq___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_shiftCoord(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_maxList___redArg___boxed(lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_maxList___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_maxList_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_countOutside_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
uint8_t lean_int_dec_le(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_maxList_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_minList(lean_object*, lean_object*);
static lean_object* l_SteinerTree_Rectilinear_countOutside___closed__0;
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_maxList(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_countOutside_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_rightEdges(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_leftEdges___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_minList___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_countOutside_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_shiftCoord___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_countOutside_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_countOutside(lean_object*, lean_object*, lean_object*);
lean_object* l_Int_instDecidableEq___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_maxList___redArg(lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_rightEdges___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_leftEdges(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_leftEdges_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_int_dec_lt(lean_object*, lean_object*);
uint8_t l_List_elem___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_leftEdges_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
uint8_t lean_int_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_leftEdges_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_minList___redArg___boxed(lean_object*);
static lean_object* _init_l_SteinerTree_Rectilinear_countOutside___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_alloc_closure((void*)(l_Int_instDecidableEq___boxed), 2, 0);
x_2 = lean_alloc_closure((void*)(l_instBEqOfDecidableEq___redArg___lam__0___boxed), 3, 1);
lean_closure_set(x_2, 0, x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_countOutside(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
if (lean_obj_tag(x_3) == 0)
{
lean_object* x_4; 
lean_dec_ref(x_2);
lean_dec(x_1);
x_4 = lean_unsigned_to_nat(0u);
return x_4;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_11; lean_object* x_12; uint8_t x_13; 
x_5 = lean_ctor_get(x_3, 0);
lean_inc(x_5);
x_6 = lean_ctor_get(x_3, 1);
lean_inc(x_6);
lean_dec_ref(x_3);
x_11 = l_SteinerTree_Rectilinear_countOutside___closed__0;
lean_inc_ref(x_2);
x_12 = lean_apply_1(x_2, x_5);
lean_inc(x_1);
x_13 = l_List_elem___redArg(x_11, x_12, x_1);
if (x_13 == 0)
{
lean_object* x_14; 
x_14 = lean_unsigned_to_nat(1u);
x_7 = x_14;
goto block_10;
}
else
{
lean_object* x_15; 
x_15 = lean_unsigned_to_nat(0u);
x_7 = x_15;
goto block_10;
}
block_10:
{
lean_object* x_8; lean_object* x_9; 
x_8 = l_SteinerTree_Rectilinear_countOutside(x_1, x_2, x_6);
x_9 = lean_nat_add(x_7, x_8);
lean_dec(x_8);
return x_9;
}
}
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_countOutside_match__1_splitter___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
if (lean_obj_tag(x_1) == 0)
{
lean_dec(x_3);
lean_inc(x_2);
return x_2;
}
else
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; 
x_4 = lean_ctor_get(x_1, 0);
lean_inc(x_4);
x_5 = lean_ctor_get(x_1, 1);
lean_inc(x_5);
lean_dec_ref(x_1);
x_6 = lean_apply_2(x_3, x_4, x_5);
return x_6;
}
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_countOutside_match__1_splitter(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_countOutside_match__1_splitter___redArg(x_2, x_3, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_countOutside_match__1_splitter___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_countOutside_match__1_splitter___redArg(x_1, x_2, x_3);
lean_dec(x_2);
return x_4;
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_countOutside_match__1_splitter___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_countOutside_match__1_splitter(x_1, x_2, x_3, x_4);
lean_dec(x_3);
return x_5;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_shiftCoord(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; uint8_t x_6; 
x_5 = lean_apply_1(x_1, x_4);
x_6 = lean_int_dec_eq(x_5, x_2);
if (x_6 == 0)
{
return x_5;
}
else
{
lean_dec(x_5);
lean_inc(x_3);
return x_3;
}
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_shiftCoord___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_SteinerTree_Rectilinear_shiftCoord(x_1, x_2, x_3, x_4);
lean_dec(x_3);
lean_dec(x_2);
return x_5;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_leftEdges(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
if (lean_obj_tag(x_3) == 0)
{
lean_object* x_4; 
lean_dec_ref(x_1);
x_4 = lean_unsigned_to_nat(0u);
return x_4;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_15; lean_object* x_16; lean_object* x_22; uint8_t x_23; 
x_5 = lean_ctor_get(x_3, 0);
lean_inc(x_5);
x_6 = lean_ctor_get(x_3, 1);
lean_inc(x_6);
lean_dec_ref(x_3);
x_15 = lean_ctor_get(x_5, 0);
lean_inc(x_15);
x_16 = lean_ctor_get(x_5, 1);
lean_inc(x_16);
lean_dec(x_5);
lean_inc_ref(x_1);
lean_inc(x_15);
x_22 = lean_apply_1(x_1, x_15);
x_23 = lean_int_dec_eq(x_22, x_2);
lean_dec(x_22);
if (x_23 == 0)
{
goto block_21;
}
else
{
lean_object* x_24; uint8_t x_25; 
lean_inc_ref(x_1);
lean_inc(x_16);
x_24 = lean_apply_1(x_1, x_16);
x_25 = lean_int_dec_lt(x_24, x_2);
lean_dec(x_24);
if (x_25 == 0)
{
goto block_21;
}
else
{
lean_dec(x_16);
lean_dec(x_15);
goto block_14;
}
}
block_10:
{
lean_object* x_8; lean_object* x_9; 
x_8 = l_SteinerTree_Rectilinear_leftEdges(x_1, x_2, x_6);
x_9 = lean_nat_add(x_7, x_8);
lean_dec(x_8);
return x_9;
}
block_12:
{
lean_object* x_11; 
x_11 = lean_unsigned_to_nat(0u);
x_7 = x_11;
goto block_10;
}
block_14:
{
lean_object* x_13; 
x_13 = lean_unsigned_to_nat(1u);
x_7 = x_13;
goto block_10;
}
block_21:
{
lean_object* x_17; uint8_t x_18; 
lean_inc_ref(x_1);
x_17 = lean_apply_1(x_1, x_16);
x_18 = lean_int_dec_eq(x_17, x_2);
lean_dec(x_17);
if (x_18 == 0)
{
lean_dec(x_15);
goto block_12;
}
else
{
lean_object* x_19; uint8_t x_20; 
lean_inc_ref(x_1);
x_19 = lean_apply_1(x_1, x_15);
x_20 = lean_int_dec_lt(x_19, x_2);
lean_dec(x_19);
if (x_20 == 0)
{
goto block_12;
}
else
{
goto block_14;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_leftEdges___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_SteinerTree_Rectilinear_leftEdges(x_1, x_2, x_3);
lean_dec(x_2);
return x_4;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_rightEdges(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
if (lean_obj_tag(x_3) == 0)
{
lean_object* x_4; 
lean_dec_ref(x_1);
x_4 = lean_unsigned_to_nat(0u);
return x_4;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_15; lean_object* x_16; lean_object* x_22; uint8_t x_23; 
x_5 = lean_ctor_get(x_3, 0);
lean_inc(x_5);
x_6 = lean_ctor_get(x_3, 1);
lean_inc(x_6);
lean_dec_ref(x_3);
x_15 = lean_ctor_get(x_5, 0);
lean_inc(x_15);
x_16 = lean_ctor_get(x_5, 1);
lean_inc(x_16);
lean_dec(x_5);
lean_inc_ref(x_1);
lean_inc(x_15);
x_22 = lean_apply_1(x_1, x_15);
x_23 = lean_int_dec_eq(x_22, x_2);
lean_dec(x_22);
if (x_23 == 0)
{
goto block_21;
}
else
{
lean_object* x_24; uint8_t x_25; 
lean_inc_ref(x_1);
lean_inc(x_16);
x_24 = lean_apply_1(x_1, x_16);
x_25 = lean_int_dec_lt(x_2, x_24);
lean_dec(x_24);
if (x_25 == 0)
{
goto block_21;
}
else
{
lean_dec(x_16);
lean_dec(x_15);
goto block_14;
}
}
block_10:
{
lean_object* x_8; lean_object* x_9; 
x_8 = l_SteinerTree_Rectilinear_rightEdges(x_1, x_2, x_6);
x_9 = lean_nat_add(x_7, x_8);
lean_dec(x_8);
return x_9;
}
block_12:
{
lean_object* x_11; 
x_11 = lean_unsigned_to_nat(0u);
x_7 = x_11;
goto block_10;
}
block_14:
{
lean_object* x_13; 
x_13 = lean_unsigned_to_nat(1u);
x_7 = x_13;
goto block_10;
}
block_21:
{
lean_object* x_17; uint8_t x_18; 
lean_inc_ref(x_1);
x_17 = lean_apply_1(x_1, x_16);
x_18 = lean_int_dec_eq(x_17, x_2);
lean_dec(x_17);
if (x_18 == 0)
{
lean_dec(x_15);
goto block_12;
}
else
{
lean_object* x_19; uint8_t x_20; 
lean_inc_ref(x_1);
x_19 = lean_apply_1(x_1, x_15);
x_20 = lean_int_dec_lt(x_2, x_19);
lean_dec(x_19);
if (x_20 == 0)
{
goto block_12;
}
else
{
goto block_14;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_rightEdges___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_SteinerTree_Rectilinear_rightEdges(x_1, x_2, x_3);
lean_dec(x_2);
return x_4;
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_leftEdges_match__1_splitter___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
if (lean_obj_tag(x_1) == 0)
{
lean_dec(x_3);
lean_inc(x_2);
return x_2;
}
else
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_4 = lean_ctor_get(x_1, 0);
lean_inc(x_4);
x_5 = lean_ctor_get(x_1, 1);
lean_inc(x_5);
lean_dec_ref(x_1);
x_6 = lean_ctor_get(x_4, 0);
lean_inc(x_6);
x_7 = lean_ctor_get(x_4, 1);
lean_inc(x_7);
lean_dec(x_4);
x_8 = lean_apply_3(x_3, x_6, x_7, x_5);
return x_8;
}
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_leftEdges_match__1_splitter(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_leftEdges_match__1_splitter___redArg(x_2, x_3, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_leftEdges_match__1_splitter___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_leftEdges_match__1_splitter___redArg(x_1, x_2, x_3);
lean_dec(x_2);
return x_4;
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_leftEdges_match__1_splitter___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_leftEdges_match__1_splitter(x_1, x_2, x_3, x_4);
lean_dec(x_3);
return x_5;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_maxList___redArg(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lean_ctor_get(x_1, 1);
if (lean_obj_tag(x_2) == 0)
{
lean_object* x_3; 
x_3 = lean_ctor_get(x_1, 0);
lean_inc(x_3);
return x_3;
}
else
{
lean_object* x_4; lean_object* x_5; uint8_t x_6; 
x_4 = lean_ctor_get(x_1, 0);
x_5 = l_SteinerTree_Rectilinear_maxList___redArg(x_2);
x_6 = lean_int_dec_le(x_4, x_5);
if (x_6 == 0)
{
lean_dec(x_5);
lean_inc(x_4);
return x_4;
}
else
{
return x_5;
}
}
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_maxList(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_SteinerTree_Rectilinear_maxList___redArg(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_maxList___redArg___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_SteinerTree_Rectilinear_maxList___redArg(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_maxList___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_SteinerTree_Rectilinear_maxList(x_1, x_2);
lean_dec(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_maxList_match__1_splitter___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = lean_ctor_get(x_1, 1);
if (lean_obj_tag(x_4) == 0)
{
lean_object* x_5; lean_object* x_6; 
lean_dec(x_3);
x_5 = lean_ctor_get(x_1, 0);
lean_inc(x_5);
lean_dec(x_1);
x_6 = lean_apply_2(x_2, x_5, lean_box(0));
return x_6;
}
else
{
lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; 
lean_inc_ref(x_4);
lean_dec(x_2);
x_7 = lean_ctor_get(x_1, 0);
lean_inc(x_7);
lean_dec(x_1);
x_8 = lean_ctor_get(x_4, 0);
lean_inc(x_8);
x_9 = lean_ctor_get(x_4, 1);
lean_inc(x_9);
lean_dec_ref(x_4);
x_10 = lean_apply_4(x_3, x_7, x_8, x_9, lean_box(0));
return x_10;
}
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_maxList_match__1_splitter(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l___private_SteinerTree_Rectilinear_HananGrid_0__SteinerTree_Rectilinear_maxList_match__1_splitter___redArg(x_2, x_4, x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_minList___redArg(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lean_ctor_get(x_1, 1);
if (lean_obj_tag(x_2) == 0)
{
lean_object* x_3; 
x_3 = lean_ctor_get(x_1, 0);
lean_inc(x_3);
return x_3;
}
else
{
lean_object* x_4; lean_object* x_5; uint8_t x_6; 
x_4 = lean_ctor_get(x_1, 0);
x_5 = l_SteinerTree_Rectilinear_minList___redArg(x_2);
x_6 = lean_int_dec_le(x_4, x_5);
if (x_6 == 0)
{
return x_5;
}
else
{
lean_dec(x_5);
lean_inc(x_4);
return x_4;
}
}
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_minList(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_SteinerTree_Rectilinear_minList___redArg(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_minList___redArg___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_SteinerTree_Rectilinear_minList___redArg(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_minList___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_SteinerTree_Rectilinear_minList(x_1, x_2);
lean_dec(x_1);
return x_3;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_SteinerTree_Rectilinear_Metric(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_SteinerTree_Rectilinear_HananGrid(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SteinerTree_Rectilinear_Metric(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_SteinerTree_Rectilinear_countOutside___closed__0 = _init_l_SteinerTree_Rectilinear_countOutside___closed__0();
lean_mark_persistent(l_SteinerTree_Rectilinear_countOutside___closed__0);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
