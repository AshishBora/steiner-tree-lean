// Lean compiler output
// Module: SteinerTree.Euclidean3D.Platonic
// Imports: Init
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
static lean_object* l_SteinerTree_Euclidean3D_tetV___closed__6;
static lean_object* l_SteinerTree_Euclidean3D_tetV___closed__3;
static lean_object* l_SteinerTree_Euclidean3D_tetV___closed__7;
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_distSq3(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_tetV___boxed(lean_object*);
static lean_object* l_SteinerTree_Euclidean3D_tetV___closed__0;
static lean_object* l_SteinerTree_Euclidean3D_tetV___closed__5;
static lean_object* l_SteinerTree_Euclidean3D_tetV___closed__8;
lean_object* lean_nat_to_int(lean_object*);
static lean_object* l_SteinerTree_Euclidean3D_tetV___closed__9;
static lean_object* l_SteinerTree_Euclidean3D_tetV___closed__1;
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
static lean_object* l_SteinerTree_Euclidean3D_tetV___closed__2;
static lean_object* l_SteinerTree_Euclidean3D_tetV___closed__4;
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_distSq3___boxed(lean_object*, lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
lean_object* lean_int_neg(lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_tetV(lean_object*);
static lean_object* _init_l_SteinerTree_Euclidean3D_tetV___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(1u);
x_2 = lean_nat_to_int(x_1);
return x_2;
}
}
static lean_object* _init_l_SteinerTree_Euclidean3D_tetV___closed__1() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_SteinerTree_Euclidean3D_tetV___closed__0;
x_2 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_2, 0, x_1);
lean_ctor_set(x_2, 1, x_1);
return x_2;
}
}
static lean_object* _init_l_SteinerTree_Euclidean3D_tetV___closed__2() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = l_SteinerTree_Euclidean3D_tetV___closed__1;
x_2 = l_SteinerTree_Euclidean3D_tetV___closed__0;
x_3 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_3, 0, x_2);
lean_ctor_set(x_3, 1, x_1);
return x_3;
}
}
static lean_object* _init_l_SteinerTree_Euclidean3D_tetV___closed__3() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_SteinerTree_Euclidean3D_tetV___closed__0;
x_2 = lean_int_neg(x_1);
return x_2;
}
}
static lean_object* _init_l_SteinerTree_Euclidean3D_tetV___closed__4() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_SteinerTree_Euclidean3D_tetV___closed__3;
x_2 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_2, 0, x_1);
lean_ctor_set(x_2, 1, x_1);
return x_2;
}
}
static lean_object* _init_l_SteinerTree_Euclidean3D_tetV___closed__5() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = l_SteinerTree_Euclidean3D_tetV___closed__4;
x_2 = l_SteinerTree_Euclidean3D_tetV___closed__0;
x_3 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_3, 0, x_2);
lean_ctor_set(x_3, 1, x_1);
return x_3;
}
}
static lean_object* _init_l_SteinerTree_Euclidean3D_tetV___closed__6() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = l_SteinerTree_Euclidean3D_tetV___closed__3;
x_2 = l_SteinerTree_Euclidean3D_tetV___closed__0;
x_3 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_3, 0, x_2);
lean_ctor_set(x_3, 1, x_1);
return x_3;
}
}
static lean_object* _init_l_SteinerTree_Euclidean3D_tetV___closed__7() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = l_SteinerTree_Euclidean3D_tetV___closed__6;
x_2 = l_SteinerTree_Euclidean3D_tetV___closed__3;
x_3 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_3, 0, x_2);
lean_ctor_set(x_3, 1, x_1);
return x_3;
}
}
static lean_object* _init_l_SteinerTree_Euclidean3D_tetV___closed__8() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = l_SteinerTree_Euclidean3D_tetV___closed__0;
x_2 = l_SteinerTree_Euclidean3D_tetV___closed__3;
x_3 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_3, 0, x_2);
lean_ctor_set(x_3, 1, x_1);
return x_3;
}
}
static lean_object* _init_l_SteinerTree_Euclidean3D_tetV___closed__9() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = l_SteinerTree_Euclidean3D_tetV___closed__8;
x_2 = l_SteinerTree_Euclidean3D_tetV___closed__3;
x_3 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_3, 0, x_2);
lean_ctor_set(x_3, 1, x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_tetV(lean_object* x_1) {
_start:
{
lean_object* x_2; uint8_t x_3; 
x_2 = lean_unsigned_to_nat(0u);
x_3 = lean_nat_dec_eq(x_1, x_2);
if (x_3 == 1)
{
lean_object* x_4; 
x_4 = l_SteinerTree_Euclidean3D_tetV___closed__2;
return x_4;
}
else
{
lean_object* x_5; lean_object* x_6; uint8_t x_7; 
x_5 = lean_unsigned_to_nat(1u);
x_6 = lean_nat_sub(x_1, x_5);
x_7 = lean_nat_dec_eq(x_6, x_2);
if (x_7 == 1)
{
lean_object* x_8; 
lean_dec(x_6);
x_8 = l_SteinerTree_Euclidean3D_tetV___closed__5;
return x_8;
}
else
{
lean_object* x_9; uint8_t x_10; 
x_9 = lean_nat_sub(x_6, x_5);
lean_dec(x_6);
x_10 = lean_nat_dec_eq(x_9, x_2);
lean_dec(x_9);
if (x_10 == 1)
{
lean_object* x_11; 
x_11 = l_SteinerTree_Euclidean3D_tetV___closed__7;
return x_11;
}
else
{
lean_object* x_12; 
x_12 = l_SteinerTree_Euclidean3D_tetV___closed__9;
return x_12;
}
}
}
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_tetV___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_SteinerTree_Euclidean3D_tetV(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_distSq3(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; lean_object* x_18; 
x_3 = lean_ctor_get(x_1, 1);
x_4 = lean_ctor_get(x_2, 1);
x_5 = lean_ctor_get(x_1, 0);
x_6 = lean_ctor_get(x_2, 0);
x_7 = lean_ctor_get(x_3, 0);
x_8 = lean_ctor_get(x_3, 1);
x_9 = lean_ctor_get(x_4, 0);
x_10 = lean_ctor_get(x_4, 1);
x_11 = lean_int_sub(x_5, x_6);
x_12 = lean_int_mul(x_11, x_11);
lean_dec(x_11);
x_13 = lean_int_sub(x_7, x_9);
x_14 = lean_int_mul(x_13, x_13);
lean_dec(x_13);
x_15 = lean_int_add(x_12, x_14);
lean_dec(x_14);
lean_dec(x_12);
x_16 = lean_int_sub(x_8, x_10);
x_17 = lean_int_mul(x_16, x_16);
lean_dec(x_16);
x_18 = lean_int_add(x_15, x_17);
lean_dec(x_17);
lean_dec(x_15);
return x_18;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_distSq3___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_SteinerTree_Euclidean3D_distSq3(x_1, x_2);
lean_dec_ref(x_2);
lean_dec_ref(x_1);
return x_3;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_SteinerTree_Euclidean3D_Platonic(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_SteinerTree_Euclidean3D_tetV___closed__0 = _init_l_SteinerTree_Euclidean3D_tetV___closed__0();
lean_mark_persistent(l_SteinerTree_Euclidean3D_tetV___closed__0);
l_SteinerTree_Euclidean3D_tetV___closed__1 = _init_l_SteinerTree_Euclidean3D_tetV___closed__1();
lean_mark_persistent(l_SteinerTree_Euclidean3D_tetV___closed__1);
l_SteinerTree_Euclidean3D_tetV___closed__2 = _init_l_SteinerTree_Euclidean3D_tetV___closed__2();
lean_mark_persistent(l_SteinerTree_Euclidean3D_tetV___closed__2);
l_SteinerTree_Euclidean3D_tetV___closed__3 = _init_l_SteinerTree_Euclidean3D_tetV___closed__3();
lean_mark_persistent(l_SteinerTree_Euclidean3D_tetV___closed__3);
l_SteinerTree_Euclidean3D_tetV___closed__4 = _init_l_SteinerTree_Euclidean3D_tetV___closed__4();
lean_mark_persistent(l_SteinerTree_Euclidean3D_tetV___closed__4);
l_SteinerTree_Euclidean3D_tetV___closed__5 = _init_l_SteinerTree_Euclidean3D_tetV___closed__5();
lean_mark_persistent(l_SteinerTree_Euclidean3D_tetV___closed__5);
l_SteinerTree_Euclidean3D_tetV___closed__6 = _init_l_SteinerTree_Euclidean3D_tetV___closed__6();
lean_mark_persistent(l_SteinerTree_Euclidean3D_tetV___closed__6);
l_SteinerTree_Euclidean3D_tetV___closed__7 = _init_l_SteinerTree_Euclidean3D_tetV___closed__7();
lean_mark_persistent(l_SteinerTree_Euclidean3D_tetV___closed__7);
l_SteinerTree_Euclidean3D_tetV___closed__8 = _init_l_SteinerTree_Euclidean3D_tetV___closed__8();
lean_mark_persistent(l_SteinerTree_Euclidean3D_tetV___closed__8);
l_SteinerTree_Euclidean3D_tetV___closed__9 = _init_l_SteinerTree_Euclidean3D_tetV___closed__9();
lean_mark_persistent(l_SteinerTree_Euclidean3D_tetV___closed__9);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
