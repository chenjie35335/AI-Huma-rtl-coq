From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutStqFastTypeQBHeldWaiting.
Import StqFastTypeQBHeldWaiting.

From Huma Require Import HumaDutLoadCore.

From Huma Require Import HumaDutStqFastTypeQBWakeStart HumaDutBus.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineJoint.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutStqFastTypeQBHeldDest
 HumaDutNpcDeepLdIqReturn HumaDutGprIqLayout HumaDutStqFastTypeQPlain HumaDutPipelineCoverage.

From Huma Require Import HumaDutStqFastTypeQBHeldSpan HumaDutStqFastTypeQBHeldLong HumaDutGuard
 HumaDutWbRobCommit.
From Huma Require Import HumaDutPipelineWakeYoung HumaDutCsrPathIqPairUnique HumaDutCsrPathIqPairSource
 HumaDutRobDoneSurvivor HumaDutRobDoneOrigin HumaDutStateNextLocal HumaDutStqFastTypeQBKeep
 HumaDutNpcDeepLifeWindow HumaDutStqFastTypeQBClear HumaDutCsrPathRowLaunch HumaDutEdge HumaDutStqWrite HumaDutStqFastTypeQBHeldWaiting.
Module PipelineWakeMulProtected.
Import WbRobRetained Bus LoadLogic CsrPathRowIssue.
Definition protected (s:nat->IFF) p u :=
 forall q,(p<q<=S(S p))%nat -> flag (fst(s q)) 236994=true ->
 let h:=word (fst(s q)) 236989 in
 Z.testbit (StqWrite.cut (word (fst(s p)) (GprIqLayout.arg u)) 38 32) h=true ->
 exists x,(p<=x<q)%nat /\ StqFastTypeQBClear.cleared (fst(s x)) h=true.
Theorem sound init env s p u v m :
 DutTrace.legal init env s (S(S(S p))) -> StqFastTypeQPlain.no_atomic s (S(S(S p))) ->
 (0<p)%nat -> (u<6)%nat ->
 flag (fst(s p)) (CsrPathRowLaunch.emit u)=true ->
 StqFastTypeQBHeldDest.dest (fst(s p)) u=v ->
 DutTrace.signal (env p) reset_n_id 1 1 -> DutTrace.signal (env (S(S p))) reset_n_id 1 1 ->
 StqFastTypeQBWakeStart.owner s (S(S p)) v m ->
 StateNextLocal.in_window (fst(s(S(S(S p))))) m -> protected s p u.
Proof.
 intros L3 N3 K U E Eq Power R [[Res Tag] _] Win.
 pose proof (DutEdge.previous _ _ _ _ L3) as L2.
 pose proof (DutEdge.previous _ _ _ _ L2) as L.
 pose proof (PipelineJoint.plain _ _ (S p) N3 ltac:(lia)) as N.
 pose proof (CsrPathIqPairSource.active env _ _ _ Res) as A.
 pose proof (proj1 (RobOrigin.back _ _ _ _ _ L2 (proj1 A))) as R1.
 set (n:=Z.to_nat (tag (fst(s p)) u)).
 assert (X:(n<128)%nat /\ tag (fst(s p)) u=Z.of_nat n).
 { pose proof (bitSlice_bounds 19 26 (word (fst(s p)) (GprIqLayout.arg u))) as B.
   change (0<=tag (fst(s p)) u<128) in B. unfold n. lia. }
 destruct X as [X Y].
 destruct (PipelineCoverage.combined _ _ _ _ L N) as [C [_ [P [O [D _]]]]].
 pose proof (PipelineJoint.sufficient _ _ _ _ L N C) as T.
 destruct (NpcDeepLdIqReturn.intact _ _ _ _ L N T p n u ltac:(lia) X U E Y
    (StqFastTypeQBKeep.power _ Power) ltac:(lia)) as [F [Liv W]].
 assert (Run:forall q,(p<=q<S p)%nat -> flag (fst(s q)) PhysicalGuard.running=true).
 { intros q Q. replace q with p by lia. exact (WbRobCommit.running _ _ _ _ (DutEdge.previous _ _ _ _ L) Power). }
 assert (St:StqFastTypeQBHeldLong.start s (S p) n u p) by (split;[lia|exact (conj E (conj Y Run))]).
 destruct (StqFastTypeQBHeldSpan.span _ _ _ _ n u p L ltac:(lia) X U St F Liv W (D n X) O
   ltac:(intros q Q;exfalso;lia) ltac:(intros q Q;exfalso;lia)) as [Un Z].
 destruct (Z (StqFastTypeQBKeep.power _ R1)) as [Live B].
 assert (D0:recorded_tag (fst(s(S p))) n=v).
 { rewrite <-Eq. refine (StqFastTypeQBHeldDest.owner _ _ _ _ n p u L X _ Run).
   split;[lia|exact (conj U (conj E (conj Y (conj F Un))))]. }
 assert (V:StateNextLocal.reserved (fst(s(S p))) n).
 { split;[|rewrite D0,<-Tag;exact (proj1 (proj2 A))]. split;[exact X|].
   split;[exact (StqFastTypeQBHeldWaiting.window _ _ _ _ _ L ltac:(lia) Live)|].
   intro Zero;rewrite Zero,Z.bits_0 in B;discriminate. }
 destruct (CsrPathIqPairUnique.next init env s (S(S(S p))) (S p) n m L3 N3 ltac:(lia)
   (StqFastTypeQBKeep.power _ R1) (StqFastTypeQBKeep.power _ R) V Res (eq_trans D0 (eq_sym Tag))) as [Same Hold].
 clearbody n. subst n.
 pose proof (NpcDeepLifeWindow.occupied _ _ _ _ _ L3 ltac:(lia) (proj2 (proj1 A)) X) as Keep.
 intros q Q G h Dep.
 refine (PipelineWakeYoung.excluded init env s p q m u (prefix _ _ _ _ (S q) L3 ltac:(lia))
    (PipelineJoint.plain _ _ (S q) N3 ltac:(lia)) ltac:(lia) X U E Y F _ _ G Dep).
 - intros j J. destruct (Nat.eq_dec j (S p)) as [->|];[exact Hold|].
   destruct (Nat.eq_dec j (S(S p))) as [->|];[exact Keep|apply Un;lia].
 - destruct (Nat.eq_dec q (S p)) as [->|];[exact (proj1 A)|].
   replace q with (S(S p)) by lia. exact (conj X (proj1 (RobSurvivor.member _ _ X) Win)).
Qed.
End PipelineWakeMulProtected.
