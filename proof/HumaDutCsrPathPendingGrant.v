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
From Huma Require Import HumaDutWbBase.
From Huma Require Import HumaDutRobDoneGrant HumaDutTrapPriority HumaDutRobFlags HumaDutCsrPathHead HumaDutRobDone HumaDutRobDoneLanes.
From Huma Require Import HumaDutResultCheck.
Module CsrPathPendingGrant.
Ltac check_driver k p n :=
 match goal with |- row_at cells _ _ = Some (eqn _ ?e) =>
   exact (ResultCheck.drives_ok [] (Result.P k p n) 1 e ltac:(vm_compute;reflexivity))
 end.
Section Frame.
Variables d st : State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Lemma special : RobFlags.kind st O=7 -> B 58446 true /\ B 58214 false.
Proof.
 intro K.
 pose proof (TrapPriority.kind_eq d st H 58210 281 8 ltac:(vm_compute;reflexivity) ltac:(lia)) as X.
 pose proof (TrapPriority.kind_eq d st H 58211 282 13 ltac:(vm_compute;reflexivity) ltac:(lia)) as Y.
 pose proof (TrapPriority.kind_eq d st H 58213 283 12 ltac:(vm_compute;reflexivity) ltac:(lia)) as Z.
 pose proof (gate_or d st H 58212 222 261 58210 58211 _ _ ltac:(vm_compute;reflexivity) X Y) as M.
 pose proof (gate_or d st H 58214 247 151 58212 58213 _ _ ltac:(vm_compute;reflexivity) M Z) as N.
 rewrite K in N. change (B 58214 false) in N.
 pose proof (CsrPathHead.row_mark d st H O ltac:(lia) K) as A.
 change (B 58209 true) in A.
 pose proof (gate_or d st H 58445 269 580 58209 58214 _ _ ltac:(vm_compute;reflexivity) A N) as U.
 exact (conj (gate_or d st H 58446 270 420 58445 58215 _ _ ltac:(vm_compute;reflexivity) U
    (tap_bit d st H 58215 218 284 ltac:(vm_compute;auto))) N).
Qed.
Lemma signal : B 58450 true -> B 58452 true -> flag st 58453=true.
Proof.
 intros Q N. exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land d st H 58453 279 522 58450 58452 true true ltac:(check_driver 58453 279%nat 522%nat) Q N)).
Qed.
Lemma ready : RobFlags.kind st O=7 -> 0<Done.count st -> Done.pending st O=0 ->
 flag st 89879=false -> flag st 236994=true.
Proof.
 intros K T X F. destruct (flag st 236994) eqn:R;[reflexivity|].
 exfalso. apply (Bool.diff_true_false). rewrite <-F. symmetry. apply (CsrPathHead.force _ _ H K).
 unfold RobDone.single.
 pose proof (RobGrant.logical_not d st H 58455 3 663 236994 _ ltac:(vm_compute;reflexivity)
    (tap_bit d st H 236994 849 1022 ltac:(vm_compute;auto))) as M. rewrite R in M.
 pose proof (CsrIrq.land d st H 58457 32 477 58455 57662 _ _ ltac:(vm_compute;reflexivity)
   M (RobGrant.nonempty _ _ H)) as E.
 rewrite (proj2 (Z.eqb_neq (Done.count st) 0) ltac:(lia)) in E. change (B 58457 true) in E.
 unfold CsrIrq.taken. rewrite (ReadRoute.bit_value _ _ _ _ E).
 pose proof (gate_or _ _ H 56997 114 775 56995 56996 _ _ ltac:(vm_compute;reflexivity)
    (tap_bit _ _ H 56995 104 632 ltac:(vm_compute;auto))
    (tap_bit _ _ H 56996 108 87 ltac:(vm_compute;auto))) as Y.
 destruct (flag st 56995 || flag st 56996);[reflexivity|].
 pose proof (RobGrant.logical_not _ _ H 58458 118 382 56997 _ ltac:(vm_compute;reflexivity) Y) as W.
 pose proof (CsrIrq.land d st H 58459 121 366 58457 58458 _ _ ltac:(vm_compute;reflexivity) E W) as G.
 destruct (special K) as [U V].
 pose proof (CsrIrq.land d st H 58449 277 91 58459 58446 _ _ ltac:(vm_compute;reflexivity) G U) as A.
 pose proof (CsrIrq.land d st H 58450 278 655 58449 58191 _ _ ltac:(vm_compute;reflexivity) A
    (Done.pending_test d st H 58191 218 274 0 ltac:(lia) ltac:(vm_compute;reflexivity))) as Q.
 rewrite X in Q.
 pose proof (CsrIrq.land d st H 58451 250 229 58214 158364 _ _ ltac:(vm_compute;reflexivity)
    V (tap_bit d st H 158364 13 435 ltac:(vm_compute;auto))) as D.
 pose proof (RobGrant.logical_not _ _ H 58452 251 77 58451 _ ltac:(vm_compute;reflexivity) D) as N.
 change (B 58450 true) in Q. change (B 58452 true) in N.
 exact (signal Q N).
Qed.
End Frame.
End CsrPathPendingGrant.
