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
From Huma Require Import HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadFinal HumaDutExLoadResponse
 HumaDutNpcDeepLdKeep HumaDutNpcDeepLdFlow HumaDutNpcDeepLdControl HumaDutExLoadBits HumaDutStq.
From Huma Require Import HumaDutNpcDeepLdMask.
Module NpcDeepLdWrite.
Import ReadZero NpcDeepLdMask.
Definition node_ok c :=
 atwidth (previous c) 64 /\
 drives (merged c) 64 (ExLoadBits.either (op (previous c)) (op (one c))) /\
 drives (requests c) 64 (VExprCond (op (fire c)) (op (merged c)) (op (previous c))).
Lemma cert:node_ok c0 /\ node_ok c1 /\ node_ok c2 /\
 drives (requests c3) 64 (VExprCond (op (fire c3)) (op (one c3)) (RV.lit 64 0)).
Proof. vm_compute;repeat constructor. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Variables q:Z.
Hypothesis Q:0<=q<64.
Lemma path c : connected c -> node_ok c ->
 Z.testbit (word st (id (requests c))) q =
 matched st q c || Z.testbit (word st (id (previous c))) q.
Proof.
 intros C (W&D&E). pose proof C as (T&_&_&_&_&Y).
 assert (A:good d st 64 (op (previous c)) (word st (id (previous c))))
   by exact (PhysicalPc.get _ _ H _ _ _ _ W).
 assert (B:good d st 64 (op (one c)) (word st (id (one c))))
   by exact (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ Y)).
 pose proof (ExLoadBits.drive _ _ H _ 64 _ _ ltac:(lia) D
   (ExLoadBits.disjunction _ _ _ _ _ _ _ (ExLoadBits.from_good _ _ _ _ _ A) (ExLoadBits.from_good _ _ _ _ _ B)) q Q) as X.
 unfold ExLoadBits.test in X.
 pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ _ E ltac:(lia)
    (tap_bit _ _ H _ _ _ T) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ D)) A) as M.
 rewrite (ExLoadMux.write _ _ H (requests c) _ _ (width_of _ _ _ E) (proj2 M)).
 unfold matched. destruct (flag st (id (fire c)));[|reflexivity].
 rewrite X,(mask _ _ H _ _ C Q),orb_comm. reflexivity.
Qed.
Lemma tail : Z.testbit (word st (id (requests c3))) q=matched st q c3.
Proof.
 pose proof (proj1 (Forall_forall _ _) all c3 ltac:(right;right;right;now left)) as C.
 pose proof C as (T&_&_&_&_&Y). pose proof (proj2 (proj2 (proj2 cert))) as E.
 pose proof (mux _ _ H _ _ _ _ _ _ _ _ _ 0 E ltac:(lia)
    (tap_bit _ _ H _ _ _ T) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ Y))
    ltac:(split;[lia|reflexivity])) as M.
 rewrite (ExLoadMux.write _ _ H (requests c3) _ _ (width_of _ _ _ E) (proj2 M)).
 unfold matched. destruct (flag st (id (fire c3)));[exact (mask _ _ H _ _ C Q)|apply Z.bits_0].
Qed.
Theorem actual : NpcDeepLdKeep.writing st q=existsb (matched st q) ports.
Proof.
 pose proof (proj1 (Forall_forall _ _) all) as W. destruct cert as (A&B&C&_).
 pose proof (path c0 (W c0 ltac:(now left)) A) as Y.
 change (Z.testbit (word st (id (requests c0))) q=matched st q c0 || Z.testbit (word st (id (requests c1))) q) in Y.
 change (Z.testbit (word st (id (requests c0))) q= existsb (matched st q) ports).
 rewrite Y,(path c1 (W c1 ltac:(right;now left)) B).
 change (matched st q c0 || (matched st q c1 || Z.testbit (word st (id (requests c2))) q) = existsb (matched st q) ports).
 rewrite (path c2 (W c2 ltac:(right;right;now left)) C).
 change (matched st q c0 || (matched st q c1 || (matched st q c2 || Z.testbit (word st (id (requests c3))) q)) = existsb (matched st q) ports).
 rewrite tail. cbn [ports existsb]. rewrite orb_false_r. reflexivity.
Qed.
End Circuit.
Theorem delivered d st q : observed d st -> 0<=q<64 -> NpcDeepLdFlow.response st q -> NpcDeepLdFlow.delivery st q.
Proof. intros H Q A P. apply A. rewrite (actual _ _ H _ Q). exact (selected _ _ P). Qed.
End NpcDeepLdWrite.
