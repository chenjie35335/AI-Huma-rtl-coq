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
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutExLoadMux.
Import ExLoadMux.
From Huma Require Import HumaDutExLoadPort HumaStore.
From Huma Require Import HumaDutPipelineLoadExtract HumaDutPtwNextQuery HumaDutExLoadResponse HumaDutRobFlags.
From Huma Require Import HumaDutPipelineLoadExtend HumaDutPipelineWriteParkPins HumaDutNpcBankCheck HumaDutLoadHistory.
From Huma Require Import HumaDutPipelineLoadShifted.
Module PipelineLoadExpandPins.
Import PipelineLoadShifted.
Definition forward i:= match i with
 | 14%nat=>Row (L 245568 855 717) 3 0 (L 175053 114 859) (L 284045 12 414) (L 284044 12 413) (L 94116 118 400) (L 94117 118 401) (L 368612 2 1739) (L 283910 121 383)
 | 15%nat=>Row (L 245579 855 728) 3 0 (L 175058 114 927) (L 283766 12 425) (L 283765 12 424) (L 94161 118 533) (L 94162 118 534) (L 368408 2 1535) (L 283645 122 61)
 | 16%nat=>Row (L 245590 855 739) 3 0 (L 175062 114 930) (L 283499 12 436) (L 283498 12 435) (L 94207 118 601) (L 94208 118 602) (L 368192 2 1319) (L 283361 122 62)
 | 17%nat=>Row (L 245601 855 750) 3 0 (L 175066 114 933) (L 283204 12 447) (L 283203 12 446) (L 94252 118 669) (L 94253 118 670) (L 367960 2 1087) (L 283061 122 63)
 | _=>Row (L 245601 855 750) 3 0 (L 175066 114 933) (L 283204 12 447) (L 283203 12 446) (L 94252 118 669) (L 94253 118 670) (L 367960 2 1087) (L 283061 122 63) end.
Definition cache i:= match i with
 | 14%nat=>Row (L 94279 132 164) 185 135 (L 94280 342 151) (L 282923 133 793) (L 282922 133 792) (L 94281 345 125) (L 94282 345 126) (L 367853 2 980) (L 282921 348 53)
 | 15%nat=>Row (L 94304 132 165) 185 135 (L 94305 351 111) (L 282920 133 795) (L 282919 133 794) (L 94306 355 104) (L 94308 355 105) (L 367852 2 979) (L 282918 355 635)
 | 16%nat=>Row (L 94330 132 166) 185 135 (L 94331 357 112) (L 282917 133 797) (L 282916 133 796) (L 94332 357 509) (L 94333 357 510) (L 367851 2 978) (L 282915 358 492)
 | 17%nat=>Row (L 94355 161 610) 185 135 (L 94357 360 262) (L 282914 162 487) (L 282913 162 486) (L 94358 364 212) (L 94359 364 213) (L 367850 2 977) (L 282912 375 189)
 | _=>Row (L 94355 161 610) 185 135 (L 94357 360 262) (L 282914 162 487) (L 282913 162 486) (L 94358 364 212) (L 94359 364 213) (L 367850 2 977) (L 282912 375 189) end.
Lemma checked:Forall path (map forward (seq 14 4) ++ map cache (seq 14 4)).
Proof.
 do 8 (apply Forall_cons;[vm_compute;repeat constructor;discriminate|]). constructor.
Qed.
End PipelineLoadExpandPins.
