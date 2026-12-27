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
From Huma Require Import HumaDutNpcDeepJalIqStop HumaDutNpcDeepJalIqKeep.
Import NpcDeepJalIqStop NpcDeepJalIqKeep.
From Huma Require Import HumaDutNpcDeepJalIqHeld HumaDutNpcDeepJalIqInstr HumaDutMatchFtqEdge HumaDutMatchFtqMask.
From Huma Require Import HumaDutNpcDeepJalIbFire HumaDutMatchPipe HumaDutMatchLatch HumaDutMatchPipeEdge.
Import ExMulMask.
From Huma Require Import HumaDutNpcDeepJalIbEntry HumaDutRobFlags HumaDutWbRobReflect.
Import NpcDeepJalIbFire NpcDeepJalIbEntry WbRobReflect.
From Huma Require Import HumaDutNpcDeepJalIbMux.
Import NpcDeepJalIbMux.
From Huma Require Import HumaDutNpcDeepJalIbTable HumaDutNpcDeepJalIbSelected HumaDutNpcDeepJalIbArray HumaDutNpcDeepJalIbRead.
Import NpcDeepJalIbTable NpcDeepJalIbSelected.
From Huma Require Import HumaDutNpcDeepJalIbLayout HumaDutNpcDeepJalIbBank.
Import NpcDeepJalIbLayout NpcDeepJalIbBank.
From Huma Require Import HumaDutNpcDeepJalIbEdge.
Import NpcDeepJalIbEdge MatchDecodeBus.
From Huma Require Import HumaDutNpcDeepJalIbQueue HumaDutFrontPacket HumaDutMatchFtqOrigin HumaDutMatchReplay.
Import NpcDeepJalIbQueue MatchPipeEdge NpcDeepJalPath.
From Huma Require Import HumaDutRobDoneTally.
From Huma Require Import HumaDutNpcDeepJalIbRank HumaDutSqCursor.
Import NpcDeepJalIbRank.
From Huma Require Import HumaDutNpcDeepJalIbCompare HumaDutNpcDeepJalIbOrigin.
Import NpcDeepJalIbCompare NpcDeepJalIbOrigin.
From Huma Require Import HumaDutNpcDeepJalIbUnique HumaDutStqFastTypeQBOrigin HumaDutStqFastTypeQBPack HumaDutStqFastTypeQBPrefix HumaDutStqFastTypeQBFire HumaDutGprPositivePins.
From Huma Require Import HumaDutNpcDeepJalIbAgeMatch.
Import NpcDeepJalIbAgeMatch.
From Huma Require Import HumaDutNpcDeepJalIbAgeReduce.
Import NpcDeepJalIbAgeReduce.
From Huma Require Import HumaDutNpcDeepJalIbAgePush.
Import NpcDeepJalIbAgePush.
From Huma Require Import HumaDutNpcDeepJalIbAgeDepth.
Import NpcDeepJalIbAgeDepth.
From Huma Require Import HumaDutNpcDeepJalIbAgePop.
Import NpcDeepJalIbAgePop.
From Huma Require Import HumaDutNpcDeepJalIbAgeNext.
Import NpcDeepJalIbAgeNext.
From Huma Require Import HumaDutNpcDeepJalIbAgeLive.
Import NpcDeepJalIbAgeLive.
From Huma Require Import HumaDutNpcDeepJalIbAgeOrigin HumaDutFrontTail HumaDutNpcDeepBackLeast.
From Huma Require Import HumaDutNpcDeepJalIbAgeCapacity.
Import NpcDeepJalIbAgeCapacity.
From Huma Require Import HumaDutNpcDeepJalIbAgeTail.
Import NpcDeepJalIbAgeTail.
From Huma Require Import HumaDutNpcDeepJalIbAgeDistance HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQBSpan.
Import NpcDeepJalIbAgeDistance.
From Huma Require Import HumaDutNpcDeepJalIbAgeLaunch.
Import NpcDeepJalIbAgeLaunch.
From Huma Require Import HumaDutNpcDeepJalIbAgeCover HumaDutNpcDeepLifeRow HumaDutNpcDeepBackRead.

Import NpcDeepJalIbAgeCover.
Module NpcDeepJalIbAgeRestart.
(* Count new groups since the latest redirect. A BRU redirect positions the
   tail just past the resolving group in circular order from the source. *)
Definition offset s h v:=1+(word (cycle s v) 236993-ftq (cycle s h)) mod 64.
Fixpoint span s h b v:Z:=match v with
 | O=>0
 | S x=>if Nat.leb (S x) b then age s h (S x)
         else if flag (cycle s x) 236994 then offset s h x
         else span s h b x+alloc (cycle s x)
 end.
Lemma restart s h v:
 (word (cycle s v) 236993+1) mod 64=(ftq (cycle s h)+offset s h v) mod 64.
Proof.
 unfold offset. rewrite Z.add_assoc,Z.add_mod_idemp_r by lia. f_equal;lia.
Qed.
Lemma advance init env s h b j:DutTrace.legal init env s j ->
 (0<b<=j)%nat -> reaches s h b -> 0<age s h b ->
 (forall x,(b<=x<j)%nat -> powered (env x)=true /\ flag (cycle s x) 89879=false) ->
 0<span s h b j /\ ftq (cycle s j)=(ftq (cycle s h)+span s h b j) mod 64.
Proof.
 induction j as [|j IH];intros L J R A U;[lia|].
 destruct (Nat.eq_dec b (S j)) as [->|N].
 - cbn [span]. rewrite Nat.leb_refl. exact (conj A R).
 - destruct (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) R A ltac:(intros;apply U;lia)) as [P Q].
   destruct (U j ltac:(lia)) as [W G].
   pose proof (FrontTail.update _ _ _ _ L) as X. rewrite W in X. unfold FrontTail.next in X.
   change (flag (fst (s j)) 89879=false) in G. rewrite G in X.
   change (ftq (cycle s (S j))=if flag (cycle s j) 236994 then (word (cycle s j) 236993+1) mod 64
     else (ftq (cycle s j)+alloc (cycle s j)) mod 64) in X.
   cbn [span]. rewrite (proj2 (Nat.leb_gt (S j) b) ltac:(lia)),X.
   destruct (flag (cycle s j) 236994).
   + split;[unfold offset;pose proof (Z.mod_pos_bound (word (cycle s j) 236993-ftq (cycle s h)) 64 ltac:(lia));lia|apply restart].
   + split;[pose proof (range (cycle s j));lia|].
     rewrite Q,Z.add_mod_idemp_l,Z.add_assoc by lia. reflexivity.
Qed.
Definition stable env s k t m:=
 forall a h i,rename_time env s (S t)=Some a -> NpcDeepJalIbQueue.origin s a m=Some (h,i) ->
 forall v,(a<v<k)%nat -> 64<span s h (S a) v+alloc (cycle s v) ->
 MatchFtqEdge.writes (cycle s v) (ftq (cycle s h))=false.
Lemma protect init env s k t m:
 DutTrace.legal init env s k -> (t<k)%nat -> RobEnqueue.active (cycle s (S t)) m ->
 (forall x,(S t<=x<k)%nat -> powered (env x)=true /\ flag (cycle s x) 89879=false) ->
 stable env s k t m -> NpcDeepJalIbAgeCover.stable env s k t m.
Proof.
 intros L T E W G a h i A O v V _.
 destruct (through_decode _ _ _ _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) E A O) as [(_&B&_&R&_) D].
 destruct (Z_le_gt_dec (span s h (S a) v+alloc (cycle s v)) 64) as [Y|Y];[|apply (G a h i A O v V);lia].
 assert (U:forall x,(S a<=x<v)%nat -> powered (env x)=true /\ flag (cycle s x) 89879=false).
 { intros x X. destruct (Nat.lt_ge_cases x (S t)) as [J|J];[|apply W;lia].
   specialize (D x ltac:(lia)). apply andb_true_iff in D as [P C]. apply negb_true_iff in C.
   destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ x L ltac:(lia))) as [d H].
   exact (conj P (proj1 (NpcDeepJalIbAgeTail.normal d (cycle s x) H C))). }
 destruct (advance init env s h (S a) v (WbRobRetained.prefix _ _ _ _ v L ltac:(lia)) ltac:(lia) R ltac:(lia) U) as [P Q].
 exact (separated _ _ _ Q P Y).
Qed.
Theorem allocation init env s k l t m:DutTrace.legal init env s k ->
 RobEnqueue.active (cycle s (S t)) m -> NpcDeepPickAssignment.path s t m k l ->
 GprOriginMatch.insn (packet s t m) mod 128=111 -> stable env s k t m ->
 evidence env s k (packet s t m).
Proof.
 intros L E (i&B&W&R) J S0.
 pose proof (proj1 B) as T. pose proof (proj1 (proj2 B)) as I.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (NpcDeepLifeRow.duration _ _ _ _ _ _ L B (NpcDeepBackRead.current _ _ l _ H I R)) as U.
 exact (NpcDeepJalIbAgeOrigin.allocation _ _ _ k t m L ltac:(lia) E J
   (NpcDeepJalIbAgeCover.protect _ _ _ k t m L ltac:(lia) E U (protect _ _ _ k t m L ltac:(lia) E U S0))).
Qed.
End NpcDeepJalIbAgeRestart.
