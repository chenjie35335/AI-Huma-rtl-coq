From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan.
Import StateNextPlan.
Module StateNextReplay3.
Definition plans := [
  Plan 13 (L 234168 847 846) (L 353266 116 410) [
    Stage (L 174241 13 383) (L 174242 57 15) (L 353063 156 469);
    Stage (L 174239 13 351) (L 174240 56 425) (L 353064 133 756);
    Stage (L 174237 13 319) (L 174238 56 393) (L 353065 132 128);
    Stage (L 174235 13 287) (L 174236 56 361) (L 353067 130 39);
    Stage (L 174233 13 255) (L 174234 56 329) (L 353068 125 216);
    Stage (L 174231 13 223) (L 174232 56 297) (L 353069 122 670);
    Stage (L 174228 13 191) (L 174229 56 265) (L 353070 120 107);
    Stage (L 174226 13 159) (L 174227 56 233) (L 353071 116 383)] (L 174225 110 491);
  Plan 14 (L 234169 847 847) (L 352832 116 411) [
    Stage (L 174267 13 384) (L 174268 57 16) (L 352638 156 468);
    Stage (L 174265 13 352) (L 174266 56 426) (L 352639 133 755);
    Stage (L 174263 13 320) (L 174264 56 394) (L 352640 132 127);
    Stage (L 174261 13 288) (L 174262 56 362) (L 352641 130 38);
    Stage (L 174259 13 256) (L 174260 56 330) (L 352642 125 215);
    Stage (L 174257 13 224) (L 174258 56 298) (L 352643 122 669);
    Stage (L 174254 13 192) (L 174255 56 266) (L 352644 120 106);
    Stage (L 174252 13 160) (L 174253 56 234) (L 352645 116 382)] (L 174251 110 492);
  Plan 15 (L 234170 847 848) (L 352424 116 412) [
    Stage (L 174294 13 385) (L 174295 57 17) (L 352211 156 467);
    Stage (L 174292 13 353) (L 174293 56 427) (L 352212 133 754);
    Stage (L 174290 13 321) (L 174291 56 395) (L 352213 132 126);
    Stage (L 174288 13 289) (L 174289 56 363) (L 352215 130 37);
    Stage (L 174286 13 257) (L 174287 56 331) (L 352216 125 214);
    Stage (L 174284 13 225) (L 174285 56 299) (L 352217 122 668);
    Stage (L 174280 13 193) (L 174283 56 267) (L 352218 120 105);
    Stage (L 174278 13 161) (L 174279 56 235) (L 352219 116 381)] (L 174277 110 493);
  Plan 16 (L 234171 847 849) (L 351973 116 413) [
    Stage (L 174320 13 386) (L 174321 57 18) (L 351761 156 466);
    Stage (L 174318 13 354) (L 174319 56 428) (L 351762 133 753);
    Stage (L 174316 13 322) (L 174317 56 396) (L 351764 132 125);
    Stage (L 174314 13 290) (L 174315 56 364) (L 351765 130 36);
    Stage (L 174312 13 258) (L 174313 56 332) (L 351766 125 213);
    Stage (L 174310 13 226) (L 174311 56 300) (L 351767 122 667);
    Stage (L 174308 13 194) (L 174309 56 268) (L 351768 120 104);
    Stage (L 174305 13 162) (L 174306 56 236) (L 351769 116 380)] (L 174304 110 494)].
Lemma checked : Forall StateNextPlan.valid plans.
Proof. do 4 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
End StateNextReplay3.
