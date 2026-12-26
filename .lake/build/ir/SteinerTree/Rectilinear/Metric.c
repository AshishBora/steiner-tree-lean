// Lean compiler output
// Module: SteinerTree.Rectilinear.Metric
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
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_l1TreeLen(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_l1Dist___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_edgeLen1D_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_sumFin___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_edgeLen1D(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_edgeLen1D_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_origin(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_l1Dist(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_to_int(lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_sumFin_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_sumFin_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_edgeLen1D_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_sumFin___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_origin___boxed(lean_object*, lean_object*);
lean_object* lean_int_sub(lean_object*, lean_object*);
lean_object* lean_nat_abs(lean_object*);
static lean_object* l_SteinerTree_Rectilinear_origin___closed__0;
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_sumFin___lam__0___boxed(lean_object*, lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
lean_object* l_Fin_succ___redArg(lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_sumFin_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_l1TreeLen___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_l1Dist___boxed(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_sumFin(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_edgeLen1D_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_sumFin_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_SteinerTree_Rectilinear_origin___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(0u);
x_2 = lean_nat_to_int(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_origin(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_SteinerTree_Rectilinear_origin___closed__0;
return x_3;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_origin___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_SteinerTree_Rectilinear_origin(x_1, x_2);
lean_dec(x_2);
lean_dec(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_sumFin___lam__0(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; 
x_3 = l_Fin_succ___redArg(x_2);
x_4 = lean_apply_1(x_1, x_3);
return x_4;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_sumFin(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; uint8_t x_4; 
x_3 = lean_unsigned_to_nat(0u);
x_4 = lean_nat_dec_eq(x_1, x_3);
if (x_4 == 1)
{
lean_dec_ref(x_2);
return x_3;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; 
lean_inc_ref(x_2);
x_5 = lean_alloc_closure((void*)(l_SteinerTree_Rectilinear_sumFin___lam__0___boxed), 2, 1);
lean_closure_set(x_5, 0, x_2);
x_6 = lean_unsigned_to_nat(1u);
x_7 = lean_nat_sub(x_1, x_6);
x_8 = lean_nat_add(x_7, x_6);
x_9 = lean_nat_mod(x_3, x_8);
lean_dec(x_8);
x_10 = lean_apply_1(x_2, x_9);
x_11 = l_SteinerTree_Rectilinear_sumFin(x_7, x_5);
lean_dec(x_7);
x_12 = lean_nat_add(x_10, x_11);
lean_dec(x_11);
lean_dec(x_10);
return x_12;
}
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_sumFin___lam__0___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_SteinerTree_Rectilinear_sumFin___lam__0(x_1, x_2);
lean_dec(x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_sumFin___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_SteinerTree_Rectilinear_sumFin(x_1, x_2);
lean_dec(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_sumFin_match__1_splitter___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; uint8_t x_6; 
x_5 = lean_unsigned_to_nat(0u);
x_6 = lean_nat_dec_eq(x_1, x_5);
if (x_6 == 1)
{
lean_object* x_7; 
lean_dec(x_4);
x_7 = lean_apply_1(x_3, x_2);
return x_7;
}
else
{
lean_object* x_8; lean_object* x_9; lean_object* x_10; 
lean_dec(x_3);
x_8 = lean_unsigned_to_nat(1u);
x_9 = lean_nat_sub(x_1, x_8);
x_10 = lean_apply_2(x_4, x_9, x_2);
return x_10;
}
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_sumFin_match__1_splitter(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_sumFin_match__1_splitter___redArg(x_2, x_3, x_4, x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_sumFin_match__1_splitter___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_sumFin_match__1_splitter___redArg(x_1, x_2, x_3, x_4);
lean_dec(x_1);
return x_5;
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_sumFin_match__1_splitter___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_sumFin_match__1_splitter(x_1, x_2, x_3, x_4, x_5);
lean_dec(x_2);
return x_6;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_l1Dist___lam__0(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; 
lean_inc(x_3);
x_4 = lean_apply_1(x_1, x_3);
x_5 = lean_apply_1(x_2, x_3);
x_6 = lean_int_sub(x_4, x_5);
lean_dec(x_5);
lean_dec(x_4);
x_7 = lean_nat_abs(x_6);
lean_dec(x_6);
return x_7;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_l1Dist(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; 
x_4 = lean_alloc_closure((void*)(l_SteinerTree_Rectilinear_l1Dist___lam__0), 3, 2);
lean_closure_set(x_4, 0, x_2);
lean_closure_set(x_4, 1, x_3);
x_5 = l_SteinerTree_Rectilinear_sumFin(x_1, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_l1Dist___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_SteinerTree_Rectilinear_l1Dist(x_1, x_2, x_3);
lean_dec(x_1);
return x_4;
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_edgeLen1D(lean_object* x_1, lean_object* x_2) {
_start:
{
if (lean_obj_tag(x_2) == 0)
{
lean_object* x_3; 
lean_dec_ref(x_1);
x_3 = lean_unsigned_to_nat(0u);
return x_3;
}
else
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; 
x_4 = lean_ctor_get(x_2, 0);
lean_inc(x_4);
x_5 = lean_ctor_get(x_2, 1);
lean_inc(x_5);
lean_dec_ref(x_2);
x_6 = lean_ctor_get(x_4, 0);
lean_inc(x_6);
x_7 = lean_ctor_get(x_4, 1);
lean_inc(x_7);
lean_dec(x_4);
lean_inc_ref(x_1);
x_8 = lean_apply_1(x_1, x_6);
lean_inc_ref(x_1);
x_9 = lean_apply_1(x_1, x_7);
x_10 = lean_int_sub(x_8, x_9);
lean_dec(x_9);
lean_dec(x_8);
x_11 = lean_nat_abs(x_10);
lean_dec(x_10);
x_12 = l_SteinerTree_Rectilinear_edgeLen1D(x_1, x_5);
x_13 = lean_nat_add(x_11, x_12);
lean_dec(x_12);
lean_dec(x_11);
return x_13;
}
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_l1TreeLen(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
if (lean_obj_tag(x_3) == 0)
{
lean_object* x_4; 
lean_dec_ref(x_2);
x_4 = lean_unsigned_to_nat(0u);
return x_4;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; 
x_5 = lean_ctor_get(x_3, 0);
lean_inc(x_5);
x_6 = lean_ctor_get(x_3, 1);
lean_inc(x_6);
lean_dec_ref(x_3);
x_7 = lean_ctor_get(x_5, 0);
lean_inc(x_7);
x_8 = lean_ctor_get(x_5, 1);
lean_inc(x_8);
lean_dec(x_5);
lean_inc_ref(x_2);
x_9 = lean_apply_1(x_2, x_7);
lean_inc_ref(x_2);
x_10 = lean_apply_1(x_2, x_8);
x_11 = l_SteinerTree_Rectilinear_l1Dist(x_1, x_9, x_10);
x_12 = l_SteinerTree_Rectilinear_l1TreeLen(x_1, x_2, x_6);
x_13 = lean_nat_add(x_11, x_12);
lean_dec(x_12);
lean_dec(x_11);
return x_13;
}
}
}
LEAN_EXPORT lean_object* l_SteinerTree_Rectilinear_l1TreeLen___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_SteinerTree_Rectilinear_l1TreeLen(x_1, x_2, x_3);
lean_dec(x_1);
return x_4;
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_edgeLen1D_match__1_splitter___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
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
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_edgeLen1D_match__1_splitter(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_edgeLen1D_match__1_splitter___redArg(x_2, x_3, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_edgeLen1D_match__1_splitter___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_edgeLen1D_match__1_splitter___redArg(x_1, x_2, x_3);
lean_dec(x_2);
return x_4;
}
}
LEAN_EXPORT lean_object* l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_edgeLen1D_match__1_splitter___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_SteinerTree_Rectilinear_Metric_0__SteinerTree_Rectilinear_edgeLen1D_match__1_splitter(x_1, x_2, x_3, x_4);
lean_dec(x_3);
return x_5;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_SteinerTree_Rectilinear_Metric(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_SteinerTree_Rectilinear_origin___closed__0 = _init_l_SteinerTree_Rectilinear_origin___closed__0();
lean_mark_persistent(l_SteinerTree_Rectilinear_origin___closed__0);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
