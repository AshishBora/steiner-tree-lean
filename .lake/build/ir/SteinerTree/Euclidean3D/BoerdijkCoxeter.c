// Lean compiler output
// Module: SteinerTree.Euclidean3D.BoerdijkCoxeter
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
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_bcC___boxed(lean_object*);
static lean_object* l_SteinerTree_Euclidean3D_bcPair___closed__2;
static lean_object* l_SteinerTree_Euclidean3D_bcPair___closed__1;
static lean_object* l_SteinerTree_Euclidean3D_bcPair___closed__4;
lean_object* lean_nat_to_int(lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_bcS___boxed(lean_object*);
lean_object* l_Int_pow(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Euclidean3D_BoerdijkCoxeter_0__SteinerTree_Euclidean3D_bcPair_match__3_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Euclidean3D_BoerdijkCoxeter_0__SteinerTree_Euclidean3D_bcPair_match__3_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_bcS(lean_object*);
static lean_object* l_SteinerTree_Euclidean3D_bcPair___closed__5;
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_bcC(lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_bcPair(lean_object*);
static lean_object* l_SteinerTree_Euclidean3D_bcDistSqNum___closed__1;
static lean_object* l_SteinerTree_Euclidean3D_bcPair___closed__0;
LEAN_EXPORT lean_object* l___private_SteinerTree_Euclidean3D_BoerdijkCoxeter_0__SteinerTree_Euclidean3D_bcPair_match__3_splitter___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_int_mul(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_bcDistSqNum(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_bcPair___boxed(lean_object*);
lean_object* lean_int_add(lean_object*, lean_object*);
static lean_object* l_SteinerTree_Euclidean3D_bcPair___closed__3;
LEAN_EXPORT lean_object* l___private_SteinerTree_Euclidean3D_BoerdijkCoxeter_0__SteinerTree_Euclidean3D_bcPair_match__3_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* l_SteinerTree_Euclidean3D_bcDistSqNum___closed__0;
lean_object* lean_int_neg(lean_object*);
static lean_object* _init_l_SteinerTree_Euclidean3D_bcPair___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(1u);
x_2 = lean_nat_to_int(x_1);
return x_2;
}
}
static lean_object* _init_l_SteinerTree_Euclidean3D_bcPair___closed__1() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(0u);
x_2 = lean_nat_to_int(x_1);
return x_2;
}
}
static lean_object* _init_l_SteinerTree_Euclidean3D_bcPair___closed__2() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = l_SteinerTree_Euclidean3D_bcPair___closed__1;
x_2 = l_SteinerTree_Euclidean3D_bcPair___closed__0;
x_3 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_3, 0, x_2);
lean_ctor_set(x_3, 1, x_1);
return x_3;
}
}
static lean_object* _init_l_SteinerTree_Euclidean3D_bcPair___closed__3() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(2u);
x_2 = lean_nat_to_int(x_1);
return x_2;
}
}
static lean_object* _init_l_SteinerTree_Euclidean3D_bcPair___closed__4() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_SteinerTree_Euclidean3D_bcPair___closed__3;
x_2 = lean_int_neg(x_1);
return x_2;
}
}
static lean_object* _init_l_SteinerTree_Euclidean3D_bcPair___closed__5() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(5u);
x_2 = lean_nat_to_int(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_bcPair(lean_object* x_1) {
_start:
{
lean_object* x_2; uint8_t x_3; 
x_2 = lean_unsigned_to_nat(0u);
x_3 = lean_nat_dec_eq(x_1, x_2);
if (x_3 == 1)
{
lean_object* x_4; 
x_4 = l_SteinerTree_Euclidean3D_bcPair___closed__2;
return x_4;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; uint8_t x_8; 
x_5 = lean_unsigned_to_nat(1u);
x_6 = lean_nat_sub(x_1, x_5);
x_7 = l_SteinerTree_Euclidean3D_bcPair(x_6);
lean_dec(x_6);
x_8 = !lean_is_exclusive(x_7);
if (x_8 == 0)
{
lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; lean_object* x_18; 
x_9 = lean_ctor_get(x_7, 0);
x_10 = lean_ctor_get(x_7, 1);
x_11 = l_SteinerTree_Euclidean3D_bcPair___closed__3;
x_12 = l_SteinerTree_Euclidean3D_bcPair___closed__4;
x_13 = lean_int_mul(x_12, x_9);
x_14 = l_SteinerTree_Euclidean3D_bcPair___closed__5;
x_15 = lean_int_mul(x_14, x_10);
x_16 = lean_int_sub(x_13, x_15);
lean_dec(x_15);
lean_dec(x_13);
x_17 = lean_int_mul(x_11, x_10);
lean_dec(x_10);
x_18 = lean_int_sub(x_9, x_17);
lean_dec(x_17);
lean_dec(x_9);
lean_ctor_set(x_7, 1, x_18);
lean_ctor_set(x_7, 0, x_16);
return x_7;
}
else
{
lean_object* x_19; lean_object* x_20; lean_object* x_21; lean_object* x_22; lean_object* x_23; lean_object* x_24; lean_object* x_25; lean_object* x_26; lean_object* x_27; lean_object* x_28; lean_object* x_29; 
x_19 = lean_ctor_get(x_7, 0);
x_20 = lean_ctor_get(x_7, 1);
lean_inc(x_20);
lean_inc(x_19);
lean_dec(x_7);
x_21 = l_SteinerTree_Euclidean3D_bcPair___closed__3;
x_22 = l_SteinerTree_Euclidean3D_bcPair___closed__4;
x_23 = lean_int_mul(x_22, x_19);
x_24 = l_SteinerTree_Euclidean3D_bcPair___closed__5;
x_25 = lean_int_mul(x_24, x_20);
x_26 = lean_int_sub(x_23, x_25);
lean_dec(x_25);
lean_dec(x_23);
x_27 = lean_int_mul(x_21, x_20);
lean_dec(x_20);
x_28 = lean_int_sub(x_19, x_27);
lean_dec(x_27);
lean_dec(x_19);
x_29 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_29, 0, x_26);
lean_ctor_set(x_29, 1, x_28);
return x_29;
}
}
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_bcPair___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_SteinerTree_Euclidean3D_bcPair(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_bcC(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; 
x_2 = l_SteinerTree_Euclidean3D_bcPair(x_1);
x_3 = lean_ctor_get(x_2, 0);
lean_inc(x_3);
lean_dec_ref(x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_bcC___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_SteinerTree_Euclidean3D_bcC(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_bcS(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; 
x_2 = l_SteinerTree_Euclidean3D_bcPair(x_1);
x_3 = lean_ctor_get(x_2, 1);
lean_inc(x_3);
lean_dec_ref(x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_bcS___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_SteinerTree_Euclidean3D_bcS(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Euclidean3D_BoerdijkCoxeter_0__SteinerTree_Euclidean3D_bcPair_match__3_splitter___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; uint8_t x_5; 
x_4 = lean_unsigned_to_nat(0u);
x_5 = lean_nat_dec_eq(x_1, x_4);
if (x_5 == 1)
{
lean_dec(x_3);
lean_inc(x_2);
return x_2;
}
else
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_6 = lean_unsigned_to_nat(1u);
x_7 = lean_nat_sub(x_1, x_6);
x_8 = lean_apply_1(x_3, x_7);
return x_8;
}
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Euclidean3D_BoerdijkCoxeter_0__SteinerTree_Euclidean3D_bcPair_match__3_splitter(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_SteinerTree_Euclidean3D_BoerdijkCoxeter_0__SteinerTree_Euclidean3D_bcPair_match__3_splitter___redArg(x_2, x_3, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Euclidean3D_BoerdijkCoxeter_0__SteinerTree_Euclidean3D_bcPair_match__3_splitter___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l___private_SteinerTree_Euclidean3D_BoerdijkCoxeter_0__SteinerTree_Euclidean3D_bcPair_match__3_splitter___redArg(x_1, x_2, x_3);
lean_dec(x_2);
lean_dec(x_1);
return x_4;
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Euclidean3D_BoerdijkCoxeter_0__SteinerTree_Euclidean3D_bcPair_match__3_splitter___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_SteinerTree_Euclidean3D_BoerdijkCoxeter_0__SteinerTree_Euclidean3D_bcPair_match__3_splitter(x_1, x_2, x_3, x_4);
lean_dec(x_3);
lean_dec(x_2);
return x_5;
}
}
static lean_object* _init_l_SteinerTree_Euclidean3D_bcDistSqNum___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(27u);
x_2 = lean_nat_to_int(x_1);
return x_2;
}
}
static lean_object* _init_l_SteinerTree_Euclidean3D_bcDistSqNum___closed__1() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(3u);
x_2 = lean_nat_to_int(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Euclidean3D_bcDistSqNum(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; 
x_2 = l_SteinerTree_Euclidean3D_bcDistSqNum___closed__0;
x_3 = l_SteinerTree_Euclidean3D_bcDistSqNum___closed__1;
x_4 = l_Int_pow(x_3, x_1);
x_5 = l_SteinerTree_Euclidean3D_bcC(x_1);
x_6 = lean_int_sub(x_4, x_5);
lean_dec(x_5);
x_7 = lean_int_mul(x_2, x_6);
lean_dec(x_6);
x_8 = l_SteinerTree_Euclidean3D_bcPair___closed__5;
x_9 = lean_nat_to_int(x_1);
x_10 = lean_int_mul(x_8, x_9);
x_11 = lean_int_mul(x_10, x_9);
lean_dec(x_9);
lean_dec(x_10);
x_12 = lean_int_mul(x_11, x_4);
lean_dec(x_4);
lean_dec(x_11);
x_13 = lean_int_add(x_7, x_12);
lean_dec(x_12);
lean_dec(x_7);
return x_13;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_SteinerTree_Euclidean3D_BoerdijkCoxeter(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_SteinerTree_Euclidean3D_bcPair___closed__0 = _init_l_SteinerTree_Euclidean3D_bcPair___closed__0();
lean_mark_persistent(l_SteinerTree_Euclidean3D_bcPair___closed__0);
l_SteinerTree_Euclidean3D_bcPair___closed__1 = _init_l_SteinerTree_Euclidean3D_bcPair___closed__1();
lean_mark_persistent(l_SteinerTree_Euclidean3D_bcPair___closed__1);
l_SteinerTree_Euclidean3D_bcPair___closed__2 = _init_l_SteinerTree_Euclidean3D_bcPair___closed__2();
lean_mark_persistent(l_SteinerTree_Euclidean3D_bcPair___closed__2);
l_SteinerTree_Euclidean3D_bcPair___closed__3 = _init_l_SteinerTree_Euclidean3D_bcPair___closed__3();
lean_mark_persistent(l_SteinerTree_Euclidean3D_bcPair___closed__3);
l_SteinerTree_Euclidean3D_bcPair___closed__4 = _init_l_SteinerTree_Euclidean3D_bcPair___closed__4();
lean_mark_persistent(l_SteinerTree_Euclidean3D_bcPair___closed__4);
l_SteinerTree_Euclidean3D_bcPair___closed__5 = _init_l_SteinerTree_Euclidean3D_bcPair___closed__5();
lean_mark_persistent(l_SteinerTree_Euclidean3D_bcPair___closed__5);
l_SteinerTree_Euclidean3D_bcDistSqNum___closed__0 = _init_l_SteinerTree_Euclidean3D_bcDistSqNum___closed__0();
lean_mark_persistent(l_SteinerTree_Euclidean3D_bcDistSqNum___closed__0);
l_SteinerTree_Euclidean3D_bcDistSqNum___closed__1 = _init_l_SteinerTree_Euclidean3D_bcDistSqNum___closed__1();
lean_mark_persistent(l_SteinerTree_Euclidean3D_bcDistSqNum___closed__1);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
