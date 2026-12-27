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
From Huma Require Import HumaDutExAlu HumaDutExAluTree HumaDutExAluLogic HumaDutExAluSelect
  HumaDutExAluDecode HumaDutExMulWinner.
Module ExAluDecodeBus.
Import ExAlu ExAluLogic ExAluDecode.
Record cone := Cone { inputs:spec; is_add:expr; add:expr; other:expr; signals:block }.
Definition connected u a q := let s:=inputs q in
  fields s /\ valid s (is_add q) /\ valid s (add q) /\ valid s (other q) /\ checked s (signals q) /\
  size (signals q)=36 /\ drives a 1 (VExprCond (ref s (is_add q)) (ref s (add q)) (ref s (other q))) /\
  atwidth (ctrl u) 36 /\ drives (ctrl u) 36
   (VExprCond (ref s (is_add q)) (emit s (signals q)) (RV.lit 36 0)) /\
  sel (pb u) = immform s.
Definition table q := forall st c, eval st c (is_add q)=true /\
  eval st c (add q)=arithmetic c /\ bits st c (signals q)=ExAluSelect.control_word c.
Definition issued st u q c := args st (inputs q) c /\ flag st (id (sel (pa u)))=false.
Theorem decode d st u a q c :
  observed d st -> connected u a q -> table q -> issued st u q c ->
  ExAluSelect.decode st u a c.
Proof.
  intros H (F & I & X & Y & G & N & B & T & C & V) L [P Z].
  destruct (L st c) as [S [A W]].
  pose proof (evaluate _ _ H _ _ F P _ I) as U. rewrite S in U.
  pose proof (evaluate _ _ H _ _ F P _ X) as J. rewrite A in J.
  pose proof (evaluate _ _ H _ _ F P _ Y) as K.
  destruct (encoded _ _ H _ _ F P _ G) as [Q E]. rewrite N,W in Q,E.
  unfold ExAluSelect.decode. split;[exact Z|]. rewrite V. split.
  - unfold flag. rewrite (proj2 (proj2 (proj2 (proj2 P)))). reflexivity.
  - split.
    + apply (ReadRoute.bit_value d st).
      apply (Frame.compute _ _ H _ _ _ _ _ _ B).
      unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite U,J,K.
      destruct (arithmetic c);reflexivity.
    + apply (ExMulWinner.read_word _ _ H _ _ _ T). split;[exact Q|].
      apply (Frame.compute _ _ H _ _ _ _ _ _ C). apply Pack.resize_same;[lia|exact Q|].
      unfold ev. cbn [evalExpr]. fold (ev d st). rewrite U,E. reflexivity.
Qed.
End ExAluDecodeBus.
