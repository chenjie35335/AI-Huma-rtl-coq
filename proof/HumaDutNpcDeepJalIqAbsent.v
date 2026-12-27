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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqLogic.
From Huma Require Import HumaDutWalkNextIqArray.
Import MatchFtqBus WalkIq.
From Huma Require Import HumaDutWalkNextIqMask HumaDutStqPack.
From Huma Require Import HumaDutWalkNextIqRead HumaDutArbBus HumaDutLoadCore HumaDutStqWrite HumaDutWalkNextIqFlat.
Import ArbBus LoadLogic.
From Huma Require Import HumaDutNpcDeepJalIqFields HumaDutNpcDeepFormats HumaDutNpcNextDirect HumaDutStatusBits HumaDutNpcNextField
 HumaDutArb HumaDutArbGate HumaDutNpcDeepIqBranch HumaDutNpc HumaDutCsrIrq HumaDutExMulMask.
Import ReadZero NpcDeepJalIqFields.
From Huma Require Import HumaDutNpcDeepJalIqPins HumaDutWbRobMask.
Import NpcDeepJalIqPins.
From Huma Require Import HumaDutNpcDeepJalIqCircuit.
Import NpcDeepJalIqCircuit.
From Huma Require Import HumaDutNpcDeepJalIqOffset HumaDutNpcDeepJalIqOrigin
 HumaDutNpcDeepJalIqTrace HumaDutNpcDeepJalIqGroup HumaDutMatchFront HumaDutWalkNextIqOrigin HumaDutWbRobRetained
 HumaDutNpcDeepJalPdControl HumaDutNpcDeepJalPdKind HumaDutNpcDeepJalPdVote HumaDutNpcDeepJalPdTarget HumaDutNpcDeepJalPdFirst
 HumaDutNpcDeepJalFifoBase HumaDutNpcDeepJalPath HumaDutNpcDeepJalFront HumaDutNpcDeepPickAssignment HumaDutRobDoneExecute
 HumaDutRobDoneEnqueue HumaDutGprOriginMatch HumaDutMatchExtract HumaDutMatchSource HumaDutStq HumaDutMatchDecodeBus.
Import MatchFront NpcDeepJalIqOrigin.
From Huma Require Import HumaDutNpcDeepJalIqClass HumaDutNpcDeepJalPdVector HumaDutReadRoute
 HumaDutNpcNextCond HumaDutRobDoneGrant HumaDutReclaim.
Module NpcDeepJalIqAbsent.
Lemma inactive d st l : observed d st -> 0<=l<8 -> flag st (id (en (path l)))=false ->
 word st (key (cls l))=0.
Proof.
 intros H L Z. destruct (proj1 (check _ L)) as (A&D&C&F&R&S&I&M&O).
 assert (G:forall a y,drives y 1 (la (op (en (path l))) (op a)) -> atwidth a 1 ->
  PhysicalGuard.read d st (id y) false).
 { intros a y X T. pose proof (tap_bit _ _ H _ _ _ (proj1 (taps _ L))) as E. rewrite Z in E.
   exact (ReadZero.logical _ _ H _ _ _ false (flag st (id a)) X E (tap_bit _ _ H _ _ _ T)). }
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false 3 0 I ltac:(lia) (G _ _ D (width_of _ _ _ A))
    ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as X.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false 1 0 M ltac:(lia) (G _ _ F (width_of _ _ _ C))
    ltac:(split;[lia|reflexivity]) X) as Y.
 exact (MatchFtqBus.same d st _ _ _ (LoadLogic.mux _ _ H _ _ _ _ _ _ _ false 2 0 O ltac:(lia) (G _ _ S (width_of _ _ _ R)) ltac:(split;[lia|reflexivity]) Y)).
Qed.
Import NpcDeepJalPdKind.
Lemma clear d st l : observed d st -> routed d st -> 0<=l<8 -> kind st l=0 ->
 taken st l=false.
Proof.
 intros H U L X. destruct (wires _ L) as (T&P&A&J&I&B&R&D).
 pose proof (good_tap d st H 2 _ ltac:(lia) T) as K. fold (kind st l) in K. rewrite X in K.
 pose proof (NpcDeepIqBranch.equal _ _ H _ 2 _ _ _ 3 J K ltac:(split;[lia|reflexivity])) as E.
 pose proof (NpcDeepIqBranch.equal _ _ H _ 2 _ _ _ 2 I K ltac:(split;[lia|reflexivity])) as F.
 pose proof (NpcDeepIqBranch.equal _ _ H _ 2 _ _ _ 1 B K ltac:(split;[lia|reflexivity])) as G.
 
 destruct (U _ _ _ A) as [v V]. pose proof (proj2 (good_tap d st H 1 _ ltac:(lia) P)) as M.
 assert (Y:PhysicalGuard.read d st (277467-3*l) false).
 { apply (compute d st H _ _ _ _ _ _ D).
   unfold ev,decision,NpcNextCond.pickbit,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st).
   rewrite M. unfold ev,sel,join,op,RV.cast,node. cbn [evalExpr].
   unfold PhysicalGuard.read in E,F,G. unfold rd in V. rewrite V,!E,!F,!G. reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ Y).
Qed.

Lemma field_en l : 0<=l<8 ->
 ArbBus.field NpcDeepJalIqGroup.group (264+l) 1=Some (Some (Tap (id (en (path l))) 1 None 483 (Z.to_nat (721+l)))).
Proof.
 intros L. replace l with (Z.of_nat (Z.to_nat l)) by lia. remember (Z.to_nat l) as n.
 do 8 (destruct n;[vm_compute;reflexivity|]);lia.
Qed.
Theorem present init env s u r i :
 DutTrace.legal init env s u -> WalkIqOrigin.source s u=Some r -> 0<=i<8 ->
 taken (cycle s u) i=true -> StqWrite.cut (word (cycle s u) 160399) (264+i) 1=1.
Proof.
 intros L O B Y. pose proof (proj1 (WalkIqOrigin.decode _ _ _ _ _ L O)) as J.
 destruct (Stq.on_trace _ _ _ _ (WbRobRetained.prefix _ _ _ _ r L ltac:(lia))) as [d [H U]].
 destruct (flag (cycle s r) (id (en (path i)))) eqn:V.
 - apply Z.eqb_eq in V. rewrite (NpcDeepJalIqTrace.recovered _ _ _ _ _ _ _ L O) by lia.
   assert (D:ArbBus.width NpcDeepJalIqGroup.group=617) by reflexivity.
   exact (eq_trans (ArbBus.slice d _ _ (264+i) 1 (Some (Tap (id (en (path i))) 1 None 483 (Z.to_nat (721+i)))) H
   NpcDeepJalIqGroup.group_valid ltac:(lia) ltac:(lia) ltac:(rewrite D;lia) (field_en _ B)) V).
 - destruct (Stq.on_trace _ _ _ _ L) as [d' [A T]].
   pose proof (proj1 (linked _ _ _ _ _ _ L O B)) as C.
   pose proof (clear d' (cycle s u) i A T B (eq_trans C (inactive d (cycle s r) i H B V))) as F.
   congruence.
Qed.
End NpcDeepJalIqAbsent.
