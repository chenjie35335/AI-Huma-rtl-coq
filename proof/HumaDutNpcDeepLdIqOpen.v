From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutRobDoneBase.

From Huma Require Import HumaDutSqNextControl HumaDutStqFastTypeOpen.

From Huma Require Import HumaDutWbRobCommit HumaDutSqNextWb.
From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutStqFastTypeQFree HumaDutMemReadyRing.

From Huma Require Import HumaDutSqWbd.

From Huma Require Import HumaDutRobDoneCapacity.

From Huma Require Import HumaDutRobDoneOccupancy.
From Huma Require Import HumaDutStqFastTypeQRing.
From Huma Require Import HumaDutStqFastTypeQREdge.
From Huma Require Import HumaDutStqFastTypeQCredit.

From Huma Require Import HumaDutStqFastTypeQFree.
From Huma Require Import HumaDutStqFastTypeQRKeep.
From Huma Require Import HumaDutStqFastTypeQClamp.

From Huma Require Import HumaDutStqFastTypeQRShift.
From Huma Require Import HumaDutStqFastTypeQRFlush.

From Huma Require Import HumaDutStqFastTypeQRWindow.

From Huma Require Import HumaDutStqFastTypeQAck HumaDutStqFastTypeQROpen HumaDutStqFastTypeQRAll
 HumaDutStqFastTypeQRProof HumaDutFrontRetired HumaDutNpcDeepTagUnited.
Module NpcDeepLdIqOpen.
Import StqFastTypeQCredit StqFastTypeQRing RobOccupancy StqFastTypeQClamp StqFastTypeQFree
 StqFastTypeQRWindow.
Lemma lifetime start env s j p :
 DutTrace.legal start env s j -> StqFastTypeQPlain.no_atomic s j ->
 (0<j)%nat -> DutTrace.signal (env j) reset_n_id 1 1 ->
 0<=p<64 -> StqFastTypeQAck.open_entry (fst(s j)) p -> StqFastTypeOpen.lifetime s j p.
Proof.
 induction j as [|t IH];intros L N J R1 Q [X Z0];[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as O.
 destruct (RobCapacity.reset_value _ _ _ _ O) as [[|] R].
 2:{ destruct (StqFastTypeQROpen.reset _ _ _ _ L R p Q (conj X Z0)) as [x [A _]].
     rewrite (RobOccupancy.on_trace _ _ _ _ false L R) in A. lia. }
 destruct (SqNextControl.fresh (fst(s t)) p) eqn:F.
 { exists t. split;[lia|]. split;[exact F|]. intros;lia. }
 pose proof (StqFastTypeQREdge.positive _ _ _ _ O R) as I.
 destruct (NpcDeepTagUnited.shared _ _ _ _ L N (FrontRetired.pending _ _ _ _ L N)) as [D [G _]].
 pose proof (proj1 (StqFastTypeQRAll.conserved _ _ _ _ L D N
     (proj1 (StqFastTypeQRProof.maintained _ _ _ _ L D N G)))) as Total.
 pose proof (Total t ltac:(lia) R) as T. pose proof (Total (S t) ltac:(lia) R1) as U.
 pose (st:=fst(s t)).
 destruct (Frame.at_edge _ _ _ _ O) as [d H].
 destruct (StqFastTypeQRShift.valid _ _ _ _ O R) as [V B].
 assert (N0:StqFastTypeQPlain.no_atomic s t) by (intros x y M;apply N;lia).
 assert (Y:gain st<=prefix st (Done.count st)) by
   exact (Z.le_trans _ _ _ (StqFastTypeQRFlush.upper _ _ _ _ L R R1 ltac:(intros a P;apply D;lia) N0)
    (StqFastTypeQRKeep.monotone st _ _ (proj1 B))).
 destruct (rewind _ _ _ _ p L R T U Y Q X) as [K [M C]]. fold st in M,F.
 assert (L1:delta st p<MemReadyRing.count st).
 { destruct (Z_lt_ge_dec (delta st p) (MemReadyRing.count st));[assumption|].
   assert (M1:SqNextControl.fresh st p=true) by
     (apply (proj2 (exact_range d st H (proj1 T) p Q));unfold amount in M;lia). congruence. }
 assert (W:SqNextWb.live st p=true).
 { unfold SqNextWb.live,st. rewrite (WbRobCommit.running _ _ _ _ O R). fold st. rewrite F. reflexivity. }
 assert (Z1:SqWbd.wbd st p=false).
 { rewrite (proj1 (SqNextWb.on_trace _ _ _ _ _ L Q)) in Z0.
   fold st in Z0. rewrite W in Z0. destruct (SqWbd.wbd st p);[discriminate|reflexivity]. }
 destruct (IH O N0 I R Q (conj (proj2 (live d st p H Q) L1) Z1)) as (a&A&E&Prev).
 exists a. split;[lia|]. split;[exact E|]. intros b P. destruct (Nat.eq_dec b t) as [->|Ne];[exact W|apply Prev;lia].
Qed.
End NpcDeepLdIqOpen.
