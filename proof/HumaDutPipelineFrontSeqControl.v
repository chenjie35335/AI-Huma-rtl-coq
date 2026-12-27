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

Module PipelineFrontSeqControl.
Import NpcDeepJalIqStop NpcDeepJalIqKeep NpcDeepJalIqHeld.
Lemma clear d st u : observed d st -> 0<u<8 ->
 (forall i,0<=i<u -> flag st (key (stop i))=false) -> PhysicalGuard.read d st (red u) false.
Proof.
 intros H U N.
 destruct (Z.eq_dec u 1) as [->|D].
 - pose proof (tap_bit d st H 173486 327 21 ltac:(vm_compute;auto)) as E.
   pose proof (N 0 ltac:(lia)) as V. change (flag st 173486=false) in V. now rewrite V in E.
 - assert (B:1<u<8) by lia. destruct (checks _ B) as [A [W T]].
   pose proof (ArbBus.evaluate d st _ H A) as V. rewrite W in V.
   destruct V as [R V].
   assert (Z:val st (pack u)=0).
   { apply Z.bits_inj. intro i. rewrite Z.bits_0.
     destruct (Z_lt_ge_dec i 0) as [I|I];[now apply Z.testbit_neg_r|].
     destruct (Z_lt_ge_dec i 8) as [J|J].
     2:{ destruct (Z.eq_dec (val st (pack u)) 0) as [->|M];[apply Z.bits_0|].
         apply Z.bits_above_log2;[lia|]. assert (Z.log2 (val st (pack u))<8) by (apply Z.log2_lt_pow2;lia). lia. }
     rewrite <-Reclaim.extract by lia.
     change ((StqWrite.cut (val st (pack u)) i 1=?1)=false).
     destruct (Z_lt_ge_dec i u) as [K|K].
     - rewrite (ArbBus.slice d st _ i 1 _ H A ltac:(lia) ltac:(lia) ltac:(rewrite W;lia) (locate _ i B ltac:(lia))).
       exact (N i ltac:(lia)).
     - rewrite (ArbBus.slice d st _ i 1 _ H A ltac:(lia) ltac:(lia) ltac:(rewrite W;lia) (PipelineFrontContiguous.zero_pad _ i B ltac:(lia))). reflexivity. }
   rewrite Z in V. apply (compute _ _ H _ _ _ _ _ _ T).
   unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in V. rewrite V. reflexivity.
Qed.

Lemma advance d st l : observed d st -> 0<=l<7 -> flag st (fresh l)=true ->
 flag st (NpcDeepJalFifoMux.first l)=false ->
 word st (NpcDeepJalIqForward.delivered (l+1))=1 -> flag st (fresh (l+1))=true.
Proof.
 intros H L F K Y. assert (B:0<=l<8) by lia.
 assert (N:forall i,0<=i<l+1 -> flag st (key (stop i))=false).
 { intros i I. destruct (Z.eq_dec i l) as [->|W].
   - destruct (NpcDeepJalIqTruncate.conditions _ L) as [P T].
     destruct (NpcDeepJalIqForward.wires l B) as (_&_&_&R).
     pose proof (ReadRoute.bit_value _ _ _ _ (CsrIrq.land d st H _ _ _ _ _ _ _ T
      (tap_bit d st H _ _ _ (width_of (ReadZero.L _ _ _) 1 _ R)) (tap_bit d st H _ _ _ P))) as G.
     change (flag st (key (stop l))=flag st (raw_valid l) && flag st (NpcDeepJalFifoMux.first l)) in G.
     now rewrite G,K,andb_false_r.
   - destruct (flag st (key (stop i))) eqn:D;[|reflexivity].
     pose proof (cutoff _ _ _ i H B ltac:(lia) D);congruence. }
 assert (R:flag st (raw_valid (l+1))=true).
 { rewrite (NpcDeepJalIqTruncate.raw _ _ H (l+1) ltac:(lia)), (NpcDeepJalIqTruncate.enabled _ _ H _ B F). unfold flag. rewrite Y. reflexivity. }
 destruct (select_lane (l+1) ltac:(lia)) as [X [A C]].
 pose proof (RobGrant.logical_not d st H _ _ _ _ false X (clear d st (l+1) H ltac:(lia) N)) as P.
 pose proof (ReadRoute.bit_value _ _ _ _ (CsrIrq.land d st H _ _ _ _ _ _ _ A (tap_bit _ _ H _ _ _ C) P)) as G.
 change (flag st (fresh (l+1))=flag st (raw_valid (l+1)) && true) in G. now rewrite G,R.
Qed.

Definition live st l:=StqWrite.cut (NpcDeepJalIqGroup.source st) (264+l) 1=1.
Theorem packet init env s j q h k t p x :
 DutTrace.legal init env s j -> FrontPacket.path env s j q h k t p -> (x<8)%nat ->
 NpcDeepJalIbRank.on (cycle s h) x=true ->
 ((x<7)%nat -> NpcDeepJalIbRank.on (cycle s h) (S x)=false) ->
 NpcDeepJalWriteHistory.taken (cycle s h) (Z.of_nat x)=false ->
 (forall i,0<=i<8 -> (live (cycle s t) i <-> i<=Z.of_nat x)) /\
 (forall i,0<=i<8 -> NpcDeepJalPdKind.taken (cycle s k) i=false).
Proof.
 intros L P X V N D.
 pose proof (NpcDeepJalIqFirst.first _ _ _ _ _ _ _ _ _ (Z.of_nat x) L ltac:(lia) P V) as F.
 destruct P as (T&J&_&_&A&_&O&_).
 pose proof (WbRobRetained.prefix _ _ _ _ h L ltac:(lia)) as Ph.
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(lia)) as Pk.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ t L ltac:(lia))) as [dt Ht].
 destruct (Frame.at_edge _ _ _ _ Pk) as [dk Hk].
 set (l:=Z.of_nat x) in *. assert (B:0<=l<8) by lia.
 destruct (NpcDeepJalFifoTrace.origin _ _ _ _ _ l Ph B A) as [Y _].
 assert (K:NpcDeepJalPdKind.taken (cycle s k) l=false).
 { unfold NpcDeepJalWriteHistory.taken,PclenRead.lane_bit in D.
   change ((Z.shiftr (NpcDeepJalWriteBus.payload (cycle s h)) l mod 2^1=?1)=false) in D.
   rewrite <-Z.bit0_mod,Z.shiftr_spec,Z.add_0_l,Y,(PipelineFrontDirection.corrected dk (cycle s k) _ Hk) in D by lia.
   destruct (NpcDeepJalPdKind.taken (cycle s k) l);[discriminate|reflexivity]. }
 pose proof (NpcDeepJalIqFirst.live _ _ _ _ _ _ Ph B A V) as M.
 rewrite (NpcDeepJalIqTrace.recovered _ _ _ _ _ _ _ Pk O) in M by lia.
 assert (U:forall i,0<=i<8 -> live (cycle s t) i -> i<=l).
 { intros i I E. destruct (Z_le_gt_dec i l);[assumption|]. exfalso.
   specialize (N ltac:(lia)). assert (Bu:0<=l+1<8) by lia.
   pose proof (PipelineFrontPrefix.source dt _ i (l+1) Ht I ltac:(lia) E) as R.
   destruct (FrontStage.locate _ _ _ _ A) as [b W].
   pose proof (NpcDeepJalIqFirst.fresh_at _ _ _ _ _ _ _ Ph B W V) as Z.
   unfold NpcDeepJalIbRank.on in N. rewrite Nat2Z.inj_succ in N. fold l in N.
   change (flag (cycle s h) (lane (l+1))=false) in N.
   rewrite (FrontStage.replay _ _ _ _ _ _ (fun a=>flag (cycle s a) (lane (l+1))) Ph W) in N.
   - destruct W as (Q&Ready&SentB&_).
     pose proof (WbRobRetained.prefix _ _ _ _ b Ph Q) as Pb.
     destruct (Frame.at_edge _ _ _ _ Pb) as [d H].
     rewrite (choice d (cycle s b) _ H Bu),Ready in N.
     assert (G:flag (cycle s b) (NpcDeepJalFifoMux.first l)=false).
     { unfold flag. rewrite (NpcDeepJalIqForward.direction _ _ _ _ _ _ Pb B SentB). exact K. }
     assert (Y0:word (cycle s b) (NpcDeepJalIqForward.delivered (l+1))=1).
     { rewrite (NpcDeepJalIqForward.accepted _ _ _ _ _ _ Pb Bu SentB),
       (NpcDeepJalIqTrace.recovered _ _ _ _ _ _ _ Pk O) by lia. exact R. }
     rewrite (advance d (cycle s b) l H ltac:(lia) Z G Y0) in N. discriminate.
   - intros a Pa [Y0 R0]. destruct (Frame.at_edge _ _ _ _ Pa) as [d H].
     rewrite (choice d (cycle s (S a)) _ H Bu),R0. exact (NpcDeepJalIqHeld.stored _ _ _ _ _ Pa Bu Y0). }
 split.
 - intros i I. split;[exact (U i I)|intro R;exact (PipelineFrontPrefix.source dt _ l i Ht B ltac:(lia) M)].
 - intros i I. destruct (Z_lt_ge_dec i l);[apply F;lia|].
   destruct (Z.eq_dec i l) as [->|D0];[exact K|].
   destruct (NpcDeepJalPdKind.taken (cycle s k) i) eqn:E;[|reflexivity].
   pose proof (NpcDeepJalIqAbsent.present _ _ _ _ _ i Pk O I E) as Q.
   rewrite (NpcDeepJalIqTrace.recovered _ _ _ _ _ _ _ Pk O) in Q by lia.
   pose proof (U i I Q). lia.
Qed.
End PipelineFrontSeqControl.
