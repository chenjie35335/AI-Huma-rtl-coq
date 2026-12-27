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
From Huma Require Import HumaDutBus HumaDutFrame HumaDutStore HumaDutLoadCore
  HumaDutRetire HumaDutEdge HumaDutInput HumaDutRobDoneBase HumaDutRobDoneOccupancy
  HumaDutRobDoneCapacity HumaDutRobDoneRoom HumaDutRobDoneTally
  HumaDutResetDispatch HumaDutResetRename HumaDutRobDoneLaunch.
From Huma Require Import HumaDutReadZero HumaDutExLoadAgCheck HumaDutNpcNextCache HumaDutStq.
From Huma Require Import HumaDutPack HumaDutExLoadMaskCore HumaDutCsrIrq HumaDutReadRoute HumaDutRobDoneHead
 HumaDutRobDoneOffers HumaDutRobDoneEnqueue HumaDutRobDoneSpan HumaDutResetOffers HumaDutMatchDecodeBus
 HumaDutStateNextSource HumaDutWbRobEnqueue HumaDutWbRobRetained.
From Huma Require Import HumaDutStateNextOnce.
From Huma Require Import HumaDutReclaim HumaDutStateNextUnique.
From Huma Require Import HumaDutStqFastTypeQBValid HumaDutStqFastTypeQBAlive HumaDutStqFastTypeQBOrigin HumaDutMatchPipeEdge HumaDutMatchReplay.
From Huma Require Import HumaDutStqFastTypeQBNoKill HumaDutStqFastTypeQBTime HumaDutStqFastTypeQBSiblings HumaDutRobDoneOffers HumaDutRobDoneEnqueue.
Module StqFastTypeQBSpan.
Import Frame NativeStore LoadLogic RobTally MatchPipeEdge MatchReplay MatchDecodeBus
 StqFastTypeQBNoKill StqFastTypeQBTime StqFastTypeQBValid StqFastTypeQBOrigin.
Lemma decode_safe start env s j i t : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 valid (fst (s (S j))) i=true -> decode_time env s (S j)=Some t -> safe env s t (S j).
Proof.
 intros L I. induction j as [|j IH];intros V T;
 destruct (StqFastTypeQBAlive.prior _ _ _ _ _ L I V) as (P&F&M&A).
 - rewrite (begin_reset _ _ _ _ L) in P. discriminate P.
 - change ((if powered (env (S j)) then if take_decode (fst (s (S j))) then Some (S j) else
    decode_time env s (S j) else None)=Some t) in T. rewrite P in T.
   destruct (take_decode (fst (s (S j)))) eqn:D.
   + inversion T;subst. intros x X. replace x with (S j) by lia. exact (conj P (conj F M)).
   + exact (span _ _ _ _ (Nat.lt_le_incl _ _ (decode_bound _ _ _ _ T))
      (IH (DutEdge.previous _ _ _ _ L) A T) P (conj F M)).
Qed.
Lemma offer_safe start env s j i t : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 offer (fst (s (S j))) i=true -> rename_time env s (S j)=Some t -> safe env s t (S j).
Proof.
 intros L I. induction j as [|j IH];intros V T;
 destruct (offered_before _ _ _ _ _ L I V) as [P A].
 - rewrite (begin_reset _ _ _ _ L) in P. discriminate P.
 - change ((if powered (env (S j)) then if take_rename (fst (s (S j))) then decode_time env s (S j) else
    rename_time env s (S j) else None)=Some t) in T. rewrite P in T.
   pose proof (DutEdge.previous _ _ _ _ L) as J. pose proof (clear_path _ _ _ _ _ L I V) as Q.
   destruct (take_rename (fst (s (S j)))) eqn:D.
   + exact (span _ _ _ _ (Nat.lt_le_incl _ _ (decode_bound _ _ _ _ T))
       (decode_safe _ _ _ _ _ _ J I A T) P Q).
   + exact (span _ _ _ _ (Nat.lt_le_incl _ _ (rename_bound _ _ _ _ T)) (IH J A T) P Q).
Qed.
Theorem dispatch_safe start env s j i t : DutTrace.legal start env s j -> (0<j)%nat ->
 RobEnqueue.active (fst (s j)) i -> rename_time env s j=Some t -> safe env s t j.
Proof.
 intros L J [I A] T. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct j;[lia|]. exact (offer_safe _ _ _ _ _ _ L I (proj1 (proj1 (RobOffers.eligible _ _ H _ I A))) T).
Qed.
End StqFastTypeQBSpan.
