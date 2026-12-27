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
From Huma Require Import HumaDutNpcDeepJalFifoMux HumaDutNpcDeepJalFifoTrace HumaDutNpcDeepJalFifoBits HumaDutNpcDeepJalFifoEdge
 HumaDutPclenFifoRead HumaDutMatchHold HumaDutPclenFifoBus HumaDutPclenFifoData HumaDutFrontValidPins.
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqForward
 HumaDutNpcDeepJalIqAbsent.
Import NpcDeepJalIqStop NpcDeepJalIqForward.
Module NpcDeepJalIqTruncate.
Lemma conditions i:0<=i<7 ->
 located 323 (nth (Z.to_nat i) [652;648;646;644;642;640;638]%nat 0%nat) (NpcDeepJalFifoMux.first i) 1 /\
 row_at cells 327 (Bus.index (stop i))=Some (assignment (key (stop i)) 1 (la (node (raw_valid i)) (node (NpcDeepJalFifoMux.first i)))).
Proof.
 intros I. replace i with (Z.of_nat (Z.to_nat i)) by lia. remember (Z.to_nat i) as n.
 do 7 (destruct n;[vm_compute;repeat split;reflexivity|]);lia.
Qed.
Section Pins.
Variables d st:State.
Hypothesis H:observed d st.
Lemma raw i:0<=i<8 ->
 flag st (raw_valid i)=flag st 158776 && flag st (delivered i).
Proof.
 intro I. destruct (wires _ I) as (_&_&M&T).
 exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land d st H _ _ _ _ _ _ _ T
    (tap_bit d st H 158776 124 292 ltac:(vm_compute;auto))
    (tap_bit d st H _ _ _ (width_of (L _ _ _) 1 _ M)))).
Qed.
Lemma delivered_bit l:0<=l<8 -> flag st (fresh l)=true -> flag st 158776=true /\ word st (delivered l)=1.
Proof.
 intros L F. assert (X:flag st (raw_valid l)=true).
 { destruct (Z.eq_dec l 0) as [->|N];[exact F|].
   destruct (select_lane l ltac:(lia)) as [A [B C]].
   pose proof (ReadRoute.bit_value _ _ _ _ (CsrIrq.land d st H _ _ _ _ _ _ _ B
    (tap_bit d st H _ _ _ C) (tap_bit d st H _ _ _ (width_of _ _ _ A)))) as E.
   change (flag st (fresh l)=flag st (raw_valid l) && flag st (inv l)) in E. rewrite E,andb_true_iff in F. exact (proj1 F). }
 rewrite raw,andb_true_iff in X by lia. destruct X as [A B]. split;[exact A|apply Z.eqb_eq;exact B].
Qed.
Lemma enabled l:0<=l<8 -> flag st (fresh l)=true -> flag st 158776=true.
Proof. intros B V. exact (proj1 (delivered_bit _ B V)). Qed.
Lemma blocks i:0<=i<7 -> flag st 158776=true -> word st (delivered i)=1 ->
 flag st (NpcDeepJalFifoMux.first i)=true -> flag st (key (stop i))=true.
Proof.
 intros I E V D. destruct (conditions _ I) as [P T].
 destruct (wires i ltac:(lia)) as (_&_&_&R).
 pose proof (ReadRoute.bit_value _ _ _ _ (CsrIrq.land d st H _ _ _ _ _ _ _ T
    (tap_bit d st H _ _ _ (width_of (L _ _ _) 1 _ R)) (tap_bit d st H _ _ _ P))) as G.
 change (flag st (key (stop i))=flag st (raw_valid i) && flag st (NpcDeepJalFifoMux.first i)) in G. rewrite G,D,(raw i ltac:(lia)),E. unfold flag. rewrite V. reflexivity.
Qed.
End Pins.
Lemma first init env s j u r l: DutTrace.legal init env s j -> 0<=l<8 ->
 transfer s j=Sent u -> WalkIqOrigin.source s u=Some r ->
 flag (cycle s j) (fresh l)=true -> NpcDeepJalPdFirst.first (cycle s u) l.
Proof.
 intros L B T O V i I. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (NpcDeepJalPdKind.taken (cycle s u) i) eqn:D;[|reflexivity].
 pose proof (MatchFront.bound _ _ _ T) as Q.
 pose proof (WbRobRetained.prefix _ _ _ _ u L Q) as P.
 pose proof (NpcDeepJalIqAbsent.present _ _ _ _ _ i P O ltac:(lia) D) as A.
 pose proof (eq_trans (accepted _ _ _ _ _ i L ltac:(lia) T) A) as Y.
 pose proof (direction _ _ _ _ _ i L ltac:(lia) T) as X.
 assert (R:flag (cycle s j) (NpcDeepJalFifoMux.first i)=true) by (unfold flag;rewrite X;exact D).
 pose proof (blocks d _ H i ltac:(lia) (enabled d _ H l B V) Y R) as Z.
 pose proof (cutoff d (cycle s j) l i H B I Z) as F. rewrite V in F. discriminate.
Qed.
End NpcDeepJalIqTruncate.
