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


From Huma Require Import HumaDutNpcDeepJalIqTruncate HumaDutNpcDeepJalIqHeld HumaDutFrontPacket.
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqKeep HumaDutFrontStage HumaDutNpcDeepJalIqForward.

From Huma Require Import HumaDutNpcDeepJalIqFirst HumaDutNpcDeepJalIbRank
 HumaDutNpcDeepJalWriteHistory HumaDutNpcDeepJalWriteBus HumaDutPclenRead.
From Huma Require Import HumaDutPipelineFrontDirection HumaDutPipelineFrontPrefix HumaDutPipelineFrontContiguous HumaDutNpcDeepJalIqAbsent HumaDutWalkNextIqLine HumaDutWalkNextBareGroup HumaDutReadTree HumaDutRobFlags.

From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchF2BEdge HumaDutMatchF2BRead HumaDutMatchFtqEdge
 HumaDutIqCount HumaDutIqOccupied HumaDutPtabCount HumaDutFrontCount HumaDutFrontCountEdge HumaDutFrontOccupied
 HumaDutFrontFlow HumaDutFrontCarryValid HumaDutCacheFlush HumaDutPipelineWriteEmpty HumaDutFrontIq
 HumaDutWalkNextIqLookup HumaDutNpcDeepJalIbAgeLive HumaDutNpcDeepJalIbAgePush HumaDutNpcDeepJalIbAgeTail
 HumaDutNpcDeepJalIbAgeNext HumaDutRobDoneEnqueue HumaDutRobDoneTally.
Import MatchFront MatchDecodeBus FrontCount.

From Huma Require Import HumaDutPipelineFrontAdjacentQueue HumaDutPipelineFrontAdjacentHold HumaDutNpcDeepJalIbAgeCapacity.
Module PipelineFrontAdjacent.
Import PipelineFrontAdjacentQueue PipelineFrontAdjacentHold NpcDeepJalIbAgeLive.
Definition gap env s h r := (h<r)%nat /\
 (forall a,(h<=a<r)%nat -> running env s a=true) /\
 (forall a,(h<a<r)%nat -> NpcDeepJalIbAgePush.push (cycle s a)=0).
Lemma monotone s a b : (a<=b)%nat -> issued s a<=issued s b.
Proof.
 induction b;intros L.
 - replace a with O by lia. lia.
 - destruct (Nat.eq_dec a (S b)) as [->|N];[lia|]. specialize (IHb ltac:(lia)).
   cbn [issued]. destruct (IqCount.take _);cbn [Z.b2z];lia.
Qed.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Lemma site j q h k t p :
 DutTrace.legal init env s j -> FrontPacket.path env s j q h k t p ->
 exists b, FrontStage.window env s h k b /\ emit (cycle s b)=true /\
 flag (cycle s h) 108053=true /\ history env s b 0 k.
Proof.
 intros L (K&J&_&(_&F&_)&A&_).
 pose proof (WbRobRetained.prefix _ _ _ _ h L ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ P) as [d H].
 unfold MatchFtqEdge.writes in F. apply andb_true_iff in F as [F _].
 change (MatchFtqBus.enabled (cycle s h)=true) in F.
 pose proof (NpcDeepJalIbAgeTail.count d (cycle s h) H) as U.
 unfold NpcDeepJalIbAgeCapacity.alloc,NpcDeepJalIbAgePush.push in U.
 rewrite F in U. destruct (flag (cycle s h) 108053) eqn:D;[|cbn [Z.b2z] in U;lia].
 destruct (RobEnqueue.onto (NpcDeepJalIbRank.on (cycle s h)) 8 0
   ltac:(change (1<=RobTally.tally (NpcDeepJalIbRank.on (cycle s h)) 8) in U;lia)) as (i&I&V&_).
 destruct (FrontStage.locate _ _ _ _ A) as [b W].
 pose proof (NpcDeepJalIqFirst.fresh_at _ _ _ _ _ _ (Z.of_nat i) P ltac:(lia) W V) as X.
 exists b. split;[exact W|]. destruct W as (B&R&T&_).
 pose proof (MatchFront.bound _ _ _ T) as Z.
 pose proof (WbRobRetained.prefix _ _ _ _ b P B) as Pb.
 destruct (Frame.at_edge _ _ _ _ Pb) as [e G].
 pose proof (NpcDeepJalIqTruncate.enabled e (cycle s b) G (Z.of_nat i) ltac:(lia) X) as E.
 destruct (emitted _ _ _ _ Pb ltac:(lia) E) as (m&M&Q).
 rewrite T in M. injection M as ->. auto.
Qed.
Lemma gap_count b c: DutTrace.legal init env s c -> (0<b<c)%nat ->
 stable env s b c -> emit (cycle s b)=true ->
 (forall a,(b<a<c)%nat -> emit (cycle s a)=false) ->
 issued s c-size (cycle s c)=issued s b-size (cycle s b)+1.
Proof.
 induction c as [|c IH];[lia|]. intros L B R E N.
 destruct (R c ltac:(lia)) as [Y C]. rewrite (balance _ _ _ _ L ltac:(lia) Y C).
 destruct (Nat.eq_dec b c) as [->|D];[now rewrite E|].
 rewrite (N c ltac:(lia)),Z.add_0_r. apply IH;[exact (DutEdge.previous _ _ _ _ L)|lia| |exact E|].
 - intros a A. apply R;lia.
 - intros a A. apply N;lia.
Qed.
Lemma correction a :
 DutTrace.legal init env s (S a) -> powered (env a)=true ->
 clear (cycle s (S a))=false ->
 PtabCount.clear (cycle s (S a))=(IqCount.take (cycle s a) && flag (cycle s a) 173009).
Proof.
 intros L Y C. destruct (Frame.at_edge _ _ _ _ L) as [e G].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 pose proof (CacheFlush.capture _ _ _ _ 260571 866 8 331044 365 315 (node 158767) (fun st=>flag st 158767)
  L ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity)
  (fun d st G=>ReadTree.good_bit _ _ _ _ (tap_bit d st G 158767 361 13 ltac:(vm_compute;auto)))) as W.
 pose proof (ReadRoute.bit_value _ _ _ _ (CsrIrq.land d (cycle s a) H 158767 361 13 158759 173009 _ _
  ltac:(vm_compute;reflexivity) (tap_bit _ _ H 158759 119 269 ltac:(vm_compute;auto))
  (tap_bit _ _ H 173009 360 177 ltac:(vm_compute;auto)))) as M.
 unfold FrontCount.clear in C. rewrite (CacheFlush.clear e (cycle s (S a)) G),C,W,Y,M,(proj1 (FrontFlow.transfer d (cycle s a) H)). reflexivity.
Qed.

Theorem link j w q q' h r k k' t t' p p' :
 DutTrace.legal init env s j ->
 (w<=j)%nat -> FrontPacket.path env s w q h k t p -> FrontPacket.path env s j q' r k' t' p' ->
 gap env s h r ->
 (k<k')%nat /\ (forall a,(k<a<k')%nat -> IqCount.take (cycle s a)=false) /\
 (forall a,(k<=a<k')%nat -> powered (env a)=true /\
 clear (cycle s (S a))=false /\ PtabCount.clear (cycle s (S a))=(Nat.eqb a k && flag (cycle s k) 173009)).
Proof.
 intros L Limit P Q (J&R&N).
 destruct (site _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ w L Limit) P) as (b&(B&U&T&W)&E&G&(K&X&A&Z)).
 destruct (site _ _ _ _ _ _ L Q) as (c&(C&V&T'&W')&F&G'&(K'&X'&A'&Z')).
 pose proof (proj1 (proj2 Q)) as O.
 assert (D:(h<c)%nat).
 { destruct (Nat.lt_ge_cases h c);[assumption|].
   destruct (W' h ltac:(lia)) as [_ I].
   pose proof (proj2 (ready _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S h) L ltac:(lia))
     (R h ltac:(lia)))) as Y. congruence. }
 pose proof (WbRobRetained.prefix _ _ _ _ c L ltac:(lia)) as Pc.
 assert (St:forall a,(b<=a<=c)%nat -> clear (cycle s a)=false).
 { intros a I. pose proof (WbRobRetained.prefix _ _ _ _ a L ltac:(lia)) as Pa.
   destruct (Frame.at_edge _ _ _ _ Pa) as [d H].
   destruct (Nat.eq_dec a b) as [->|Y];[exact (proj2 (granted _ _ H E))|].
   destruct a as [|m];[lia|].
   destruct (Nat.lt_ge_cases m h).
   - exact (FrontCarryValid.held _ _ H (proj2 (W m ltac:(lia)))).
   - exact (proj1 (ready _ _ _ _ Pa (R m ltac:(lia)))). }
 assert (Z0:stable env s b c).
 { intros a I. split;[|apply St;lia].
   destruct (Nat.lt_ge_cases a h);[exact (proj1 (W a ltac:(lia)))|].
   specialize (R a ltac:(lia)). apply andb_true_iff in R. exact (proj1 R). }
 assert (No:forall a,(b<a<c)%nat -> emit (cycle s a)=false).
 { intros a I. destruct (emit (cycle s a)) eqn:Ex;[|reflexivity].
   destruct (Nat.lt_ge_cases h a) as [A0|A0].
   - pose proof (blocked _ _ _ a c Pc ltac:(lia) Ex (fun v B0=>R v ltac:(lia)) (fun v B0=>N v ltac:(lia))) as Y. congruence.
   - destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ a L ltac:(lia))) as [d H].
     pose proof (proj1 (granted d (cycle s a) H Ex)) as Y.
     destruct a as [|m];[lia|]. pose proof (proj2 (W m ltac:(lia))) as Y0. rewrite Y0 in Y. discriminate. }
 pose proof (gap_count b c Pc ltac:(lia) Z0 E No) as Eq.
 assert (M:(k<k')%nat).
 { destruct (Nat.lt_ge_cases k k');[assumption|]. pose proof (monotone s k' k ltac:(lia));lia. }
 assert (I:forall a,(k<a<k')%nat -> IqCount.take (cycle s a)=false).
 { intros a B0. pose proof (monotone s (S k) a ltac:(lia)) as Y.
   pose proof (monotone s (S a) k' ltac:(lia)) as Y0.
   cbn [issued] in Y,Y0. rewrite X in Y. destruct (IqCount.take (cycle s a));[cbn [Z.b2z] in *;lia|reflexivity]. }
 split;[exact M|]. split;[exact I|].
 intros a B0.
 assert (Y:powered (env a)=true /\ clear (cycle s (S a))=false).
 { split.
   - destruct (Nat.lt_ge_cases a b);[exact (proj1 (A a ltac:(lia)))|exact (proj1 (Z0 a ltac:(lia)))].
   - destruct (Nat.lt_ge_cases (S a) b);[exact (proj2 (A (S a) ltac:(lia)))|apply St;lia]. }
 split;[exact (proj1 Y)|]. split;[exact (proj2 Y)|].
 rewrite (correction _ (WbRobRetained.prefix _ _ _ _ (S a) L ltac:(lia)) (proj1 Y) (proj2 Y)).
 destruct (Nat.eqb a k) eqn:D0.
 - apply Nat.eqb_eq in D0. now rewrite D0,X.
 - apply Nat.eqb_neq in D0. rewrite (I a ltac:(lia)). reflexivity.
Qed.
End Run.
End PipelineFrontAdjacent.
