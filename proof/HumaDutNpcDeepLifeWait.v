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
From Huma Require Import HumaDutRobDoneRecovery HumaDutRobDoneCapacity HumaDutRobDoneOccupancy
 HumaDutRobDoneSpan HumaDutRobDoneStep HumaDutRobDoneCursor HumaDutRobDoneProgress
 HumaDutRobDoneRetention HumaDutRobDoneAllocation HumaDutRobDoneEnqueue
 HumaDutWbRobEdge HumaDutRetire.
From Huma Require Import HumaDutRobDoneOrigin HumaDutRobDoneRoom HumaDutWbRobRetained HumaDutMatchDecodeBus HumaDutMatchPipeEdge.
From Huma Require Import HumaDutNpcDeepLifeWindow.
From Huma Require Import HumaDutRobDonePhysical HumaDutRobDoneIndex HumaDutNpcNextDispatch HumaDutNpcNextExpect.
Module NpcDeepLifeWait.
Import NpcDeepLifeWindow.
Lemma no_irq d st : observed d st -> flag st 89879=false -> CsrIrq.taken st=false.
Proof.
 intros H F.
 pose proof (proj1 (CsrIrq.actual _ _ H)) as A.
 pose proof (CsrIrq.lor _ _ H 58454 286 41 58447 58453 _ _ ltac:(vm_compute;reflexivity) A
    (tap_bit _ _ H 58453 279 522 ltac:(vm_compute;auto))) as B.
 pose proof (CsrIrq.lor _ _ H 89878 269 585 89876 58447 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 89876 268 463 ltac:(vm_compute;auto)) A) as C.
 pose proof (CsrIrq.land _ _ H 89879 287 110 58454 89878 _ _ ltac:(vm_compute;reflexivity) B C) as D.
 rewrite (ReadRoute.bit_value _ _ _ _ D) in F.
 destruct (CsrIrq.taken st), (flag st 89876);simpl in F;congruence.
Qed.
Lemma power init env s q : DutTrace.legal init env s q ->
 MatchDecodeBus.powered (env q)=true -> DutTrace.signal (env q) reset_n_id 1 1.
Proof.
 intros L R. destruct (RobCapacity.reset_value _ _ _ _ L) as [b B].
 destruct b;[exact B|]. unfold MatchDecodeBus.powered,flag,word in R.
 pose proof (proj2 B) as B0. change (sfind 2 (env q)=value 1 0) in B0.
 rewrite B0 in R;discriminate R.
Qed.
Definition survives st n := flag st 57664=true ->
 forall x, 0<=x<Done.count st -> RobProgress.address st x=Z.of_nat n -> x<=RobRecover.offset st.
Lemma retained init env s q n :
 DutTrace.legal init env s (S q) ->
 running env s q -> MatchDecodeBus.powered (env (S q))=true ->
 survives (fst(s q)) n -> RobIndex.phy_pending (fst(s q)) n<>0 ->
 holds (fst(s q)) n.
Proof.
 intros L [R F] R' U W x X T.
 destruct (flag (fst(s q)) 57664) eqn:Y;[exact (U Y x X T)|].
 destruct (Z.le_gt_cases (RobOccupancy.used (fst(s q))) x) as [P|P];[exact P|exfalso].
 pose proof (DutEdge.previous _ _ _ _ L) as Q.
 destruct (Frame.at_edge _ _ _ _ Q) as [d H].
 assert (V:Priority.event (env q) (env (S q)) (fst(s q)) (Z.to_nat x)).
 { split;[exact (power _ _ _ _ L R')|]. split;[exact (power _ _ _ _ Q R)|].
   apply (proj2 (proj2 (RobSpan.spec d _ H) _)). unfold RobOccupancy.used in P. lia. }
 destruct (RobPhysical.event _ _ _ _ _ L V) as (_&_&_&A).
 destruct (A (Z.to_nat x) ltac:(lia)) as [_ [_ D]].
 assert (E:RobPhysical.index (fst(s q)) (Z.to_nat x)=n).
 { apply Nat2Z.inj. rewrite RobProgress.index,Z2Nat.id by lia. exact T. }
 rewrite E in D. exact (W (D (no_irq _ _ H F))).
Qed.
End NpcDeepLifeWait.
