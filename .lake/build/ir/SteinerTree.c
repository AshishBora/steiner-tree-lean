// Lean compiler output
// Module: SteinerTree
// Imports: Init SteinerTree.Rectilinear.Metric SteinerTree.Rectilinear.HananGrid SteinerTree.Rectilinear.MetricRatio SteinerTree.Euclidean3D.BoerdijkCoxeter SteinerTree.Euclidean3D.Platonic SteinerTree.Euclidean3D.LowerBounds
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
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_SteinerTree_Rectilinear_Metric(uint8_t builtin, lean_object*);
lean_object* initialize_SteinerTree_Rectilinear_HananGrid(uint8_t builtin, lean_object*);
lean_object* initialize_SteinerTree_Rectilinear_MetricRatio(uint8_t builtin, lean_object*);
lean_object* initialize_SteinerTree_Euclidean3D_BoerdijkCoxeter(uint8_t builtin, lean_object*);
lean_object* initialize_SteinerTree_Euclidean3D_Platonic(uint8_t builtin, lean_object*);
lean_object* initialize_SteinerTree_Euclidean3D_LowerBounds(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_SteinerTree(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SteinerTree_Rectilinear_Metric(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SteinerTree_Rectilinear_HananGrid(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SteinerTree_Rectilinear_MetricRatio(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SteinerTree_Euclidean3D_BoerdijkCoxeter(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SteinerTree_Euclidean3D_Platonic(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SteinerTree_Euclidean3D_LowerBounds(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
