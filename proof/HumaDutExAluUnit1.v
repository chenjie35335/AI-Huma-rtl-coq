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
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutExAlu HumaDutExAluLogic HumaDutExAluTree HumaDutExAluAdd HumaDutExMulMask.
From Huma Require Import HumaDutExAluCore HumaDutExAluRows1.
Definition u1 := ExAluLogic.Unit (L 326606 160 220)
  (ExAluLogic.Port (L 236754 849 782) (L 236750 849 778) (L 236755 849 783) (L 54223 7 610))
  (ExAluLogic.Port (L 236756 849 784) (L 236745 849 773) (L 236757 849 785) (L 54224 7 638))
  (L 54242 162 226) (L 54243 163 352) (L 54244 189 150) (L 54245 190 730)
  (ExAluLogic.Side (L 54246 193 177) (L 54247 195 186)) (ExAluLogic.Side (L 54248 193 178) (L 54249 195 187)) (ExAluLogic.Side (L 54251 193 179) (L 54253 195 188))
  (L 54250 196 572) (L 54254 197 308).
Definition adder1 := ExAluAdd.Adder (L 326595 161 295) (L 380373 7 2027) (L 326596 162 235) (L 326597 163 356) (L 54227 189 154) (L 54228 190 733) (L 54229 190 734) (L 54230 193 182).
Lemma circuit1 : ExAluCore.wired tree1 u1 adder1.
Proof.
  split;[exact wired1|]. split;[vm_compute;repeat constructor;discriminate|].
  split;[vm_compute;repeat constructor;discriminate|]. split;reflexivity.
Qed.
Lemma output1 d st c : observed d st -> Bus.routed d st -> ExAluCore.controls st tree1 u1 c ->
  word st 54558 = ExAlu.result c (word st 236755) (word st 236757).
Proof. intros H I C. exact (ExAluCore.run _ _ _ _ _ _ H I circuit1 C). Qed.
