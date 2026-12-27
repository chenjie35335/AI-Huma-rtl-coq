From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutExLoadArray HumaDutLdOwnerUpdate HumaDutNpcDeepLifeWindow
 HumaDutMatchDecodeBus HumaDutSqNextGeneration HumaDutPipelineOrigin HumaDutNpcDeepLdOrigin
 HumaDutExLoadAgHistory HumaDutExLoadAgUpdate HumaDutExLoadAgSelect HumaDutExLoadAgFinal HumaDutExLoadAgPath.
From Huma Require Import HumaDutNpcDeepLdGate HumaDutNpcDeepLdState HumaDutNpcDeepLdWindow
 HumaDutNpcDeepLdFlush HumaDutNpcDeepLdEval HumaDutLdOwnerPins HumaDutStq HumaDutStqUpdate HumaDutNpcBankCheck HumaDutResultCheck.
From Huma Require Import HumaDutNpcDeepLdCutPins HumaDutArbKill HumaDutExLoadBits HumaDutStqFastTypeQBClear.
From Huma Require Import HumaDutNpcDeepLdCut HumaDutNpcDeepMaskBase HumaDutStqFastTypeQBDispatch
 HumaDutStqFastTypeQBOr HumaDutStqFastTypeQBTrace HumaDutNpcDeepLdArmed HumaDutNpcDeepLdKeep.
Module NpcDeepLdProtect.
Import ReadZero NpcDeepLdGate NpcDeepLdCutPins NpcDeepLdCut.
Local Opaque route NpcDeepLdGate.route LdOwnerPins.route.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma prune q k:0<=q<64 -> 0<=k<32 -> NpcDeepLdState.busy st q=true ->
 Z.testbit (word st (id (upd (route q)))) k=Z.testbit (bits st q) k && negb (StqFastTypeQBClear.cleared st k).
Proof.
 intros Q I C. destruct (valid q Q) as (A&_&_&_&_&_&_&_&_&_&_&_&U&M&R&_).
 pose proof (mux _ _ H _ _ _ _ _ _ _ _ (word st (id (masked (route q)))) (bits st q) U ltac:(lia)
   (tap_bit _ _ H _ _ _ (width_of _ _ _ A)) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ M))
   (PhysicalPc.get _ _ H _ _ _ _ R)) as X.
 rewrite (ExLoadMux.write _ _ H (upd (route q)) _ _ (width_of _ _ _ U) (proj2 X)).
 destruct (NpcDeepLdGate.valid _ Q) as (_&T&_&Hc&_).
 rewrite (disj4 _ _ H _ _ Hc A),T. unfold NpcDeepLdState.busy in C. rewrite C.
 pose proof (ExLoadBits.drive d st H (masked (route q)) 32
   (VExprBinOp VBinBAnd (op (dep (route q))) (node 157134)) _ ltac:(lia) M
   (ExLoadBits.conjunction d st 32 _ _ _ _
      (ExLoadBits.from_good _ _ 32 (op (dep (route q))) _ (PhysicalPc.get _ _ H _ _ _ _ R))
      (ExLoadBits.from_good d st 32 (node 157134) _ (PhysicalPc.get d st H 157134 32 5 885 ltac:(vm_compute;auto)))) k I) as Z0.
 unfold ExLoadBits.test in Z0. rewrite Z0,(StqFastTypeQBClear.inverted d st H _ I). reflexivity.
Qed.

Lemma safe q:0<=q<64 -> flag st 89879=false -> let k:=word st 236989 in
 (flag st 236994=true -> Z.testbit (if LdOwnerUpdate.allocated st q then packet st q else bits st q) k=false) ->
 NpcDeepLdFlush.killed st q=false.
Proof.
 intros Q G k J. destruct (valid q Q) as (_&_&_&_&_&D&E&P&K&M&C&_&_&_&R&_).
 pose proof (blocked _ _ H _ _ _ _ _ _ (width_of _ _ _ C) (width_of _ _ _ D) E P K M) as Z1.
 rewrite (choose_value _ _ H q _ _ Q R C) in Z1.
 rewrite (proj1 (proj2 (NpcDeepLdFlush.alive_reset _ _ H _ Q))),G,Z1.
 destruct (flag st 236994);[|reflexivity]. specialize (J eq_refl).
 pose proof (proj1 (PhysicalPc.get d st H 236989 5 849 1017 ltac:(vm_compute;auto))) as B.
 rewrite (NpcDeepMaskBase.decode _ _ H). fold k.
 unfold bits in J. assert (X:Z.land (if LdOwnerUpdate.allocated st q then packet st q else word st (id (dep (route q)))) (2^k)=0).
 { apply Z.bits_inj. intro i. rewrite Z.land_spec,Z.bits_0. destruct (Z.eq_dec i k) as [->|U].
   - now rewrite J.
   - rewrite Z.pow2_bits_false by (unfold k in *;lia). apply andb_false_r. }
 rewrite X,Z.eqb_refl,andb_false_r. reflexivity.
Qed.
End Circuit.
Import NpcDeepLdWindow WbRobRetained.
Lemma back init env s q k a i b : DutTrace.legal init env s a -> 0<=q<64 ->
 (i<8)%nat -> 0<=b<32 -> (k<a)%nat -> pushed s q k=true ->
 packet (fst(s k)) q=StqFastTypeQBOr.code (fst(s k)) i ->
 (forall p,(k<p<a)%nat -> pushed s q p=false /\ present s q p=true) ->
 Z.testbit (bits (fst(s a)) q) b=true -> StqFastTypeQBTrace.tagged s a b k i.
Proof.
 intros L Q I B K D M W V. induction a as [|a IH];[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as P. destruct (Frame.at_edge _ _ _ _ P) as [d H].
 rewrite (NpcDeepLdCut.step _ _ _ _ _ L Q) in V.
 destruct (Nat.eq_dec a k) as [->|E].
 - unfold pushed in D. rewrite D,M,(StqFastTypeQBDispatch.chosen _ _ H _ _ I B),andb_true_iff,negb_true_iff in V.
   split;[exact (proj1 V)|]. intros t T. replace t with k by lia. exact (proj2 V).
 - destruct (W a ltac:(lia)) as [A F]. unfold pushed in A.
   rewrite A,(prune _ _ H _ _ Q B F),andb_true_iff,negb_true_iff in V.
   destruct (IH P ltac:(lia) ltac:(intros;apply W;lia) (proj1 V)) as [Z0 U].
   split;[exact Z0|]. intros t T. destruct (Nat.eq_dec t a) as [->|J];[exact (proj2 V)|apply U;lia].
Qed.
End NpcDeepLdProtect.
