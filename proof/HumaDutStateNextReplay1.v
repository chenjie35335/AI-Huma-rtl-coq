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
Module StateNextReplay1.
Definition plans := [
  Plan 5 (L 234191 847 869) (L 356786 116 402) [
    Stage (L 174030 13 375) (L 174031 57 7) (L 356575 156 477);
    Stage (L 174028 13 343) (L 174029 56 417) (L 356576 133 764);
    Stage (L 174026 13 311) (L 174027 56 385) (L 356577 132 136);
    Stage (L 174023 13 279) (L 174024 56 353) (L 356578 130 47);
    Stage (L 174021 13 247) (L 174022 56 321) (L 356579 125 224);
    Stage (L 174019 13 215) (L 174020 56 289) (L 356581 122 678);
    Stage (L 174017 13 183) (L 174018 56 257) (L 356582 120 115);
    Stage (L 174015 13 151) (L 174016 56 225) (L 356583 116 391)] (L 174014 110 483);
  Plan 6 (L 234192 847 870) (L 356337 116 403) [
    Stage (L 174058 13 376) (L 174059 57 8) (L 356123 156 476);
    Stage (L 174056 13 344) (L 174057 56 418) (L 356124 133 763);
    Stage (L 174054 13 312) (L 174055 56 386) (L 356125 132 135);
    Stage (L 174051 13 280) (L 174053 56 354) (L 356126 130 46);
    Stage (L 174049 13 248) (L 174050 56 322) (L 356128 125 223);
    Stage (L 174047 13 216) (L 174048 56 290) (L 356129 122 677);
    Stage (L 174045 13 184) (L 174046 56 258) (L 356130 120 114);
    Stage (L 174042 13 152) (L 174043 56 226) (L 356131 116 390)] (L 174041 110 484);
  Plan 7 (L 234193 847 871) (L 355887 116 404) [
    Stage (L 174084 13 377) (L 174086 57 9) (L 355672 156 475);
    Stage (L 174082 13 345) (L 174083 56 419) (L 355674 133 762);
    Stage (L 174080 13 313) (L 174081 56 387) (L 355675 132 134);
    Stage (L 174078 13 281) (L 174079 56 355) (L 355676 130 45);
    Stage (L 174075 13 249) (L 174076 56 323) (L 355678 125 222);
    Stage (L 174073 13 217) (L 174074 56 291) (L 355679 122 676);
    Stage (L 174071 13 185) (L 174072 56 259) (L 355680 120 113);
    Stage (L 174068 13 153) (L 174069 56 227) (L 355681 116 389)] (L 174067 110 485);
  Plan 8 (L 234194 847 872) (L 355437 116 405) [
    Stage (L 174111 13 378) (L 174112 57 10) (L 355221 156 474);
    Stage (L 174109 13 346) (L 174110 56 420) (L 355222 133 761);
    Stage (L 174107 13 314) (L 174108 56 388) (L 355223 132 133);
    Stage (L 174105 13 282) (L 174106 56 356) (L 355224 130 44);
    Stage (L 174103 13 250) (L 174104 56 324) (L 355225 125 221);
    Stage (L 174101 13 218) (L 174102 56 292) (L 355226 122 675);
    Stage (L 174099 13 186) (L 174100 56 260) (L 355227 120 112);
    Stage (L 174097 13 154) (L 174098 56 228) (L 355229 116 388)] (L 174096 110 486)].
Lemma checked : Forall StateNextPlan.valid plans.
Proof. do 4 (apply Forall_cons;[vm_compute;repeat split|]);constructor. Qed.
End StateNextReplay1.
