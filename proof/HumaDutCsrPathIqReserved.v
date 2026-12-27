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
From Huma Require Import HumaDutRobDoneBase.

From Huma Require Import HumaDutStateNextTag.
From Huma Require Import HumaDutWbRobRetained HumaDutRobDonePhysical HumaDutRobDoneCursor.
From Huma Require Import HumaDutStateNextProducer HumaDutWbRobEdge.
From Huma Require Import HumaDutStateNextLocal HumaDutRobDoneSurvivor.

From Huma Require Import HumaDutWbRobNonzero.

From Huma Require Import HumaDutCsrPathLink.

From Huma Require Import HumaDutCsrPathWindow HumaDutCsrNormalSlotHistory.

From Huma Require Import HumaDutCsrPathRowHistory.
From Huma Require Import HumaDutRobDoneRecovery.

From Huma Require Import HumaDutSpecCommit.
From Huma Require Import HumaDutStqFastMap HumaDutStqDataArch HumaDutCsrPathIqVersionQuiet
 HumaDutCsrPathIqByAccount HumaDutStqDataForward.
From Huma Require Import HumaDutCsrPathIqPoolCount HumaDutStqFastTypeQBFwdFree.
From Huma Require Import HumaDutCsrPathIqPool HumaDutCsrPathIqRatExact HumaDutCsrPathIqRatAlign HumaDutStateNextCounterPort.
From Huma Require Import HumaDutCsrPathIqLimitReach HumaDutFrontRetired HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutCsrPathIqLiveFinish HumaDutCsrPathIqOncePool HumaDutCsrPathIqPtrFinish.
From Huma Require Import HumaDutCsrPathIqLoadMatch.
Module CsrPathIqReserved.
Import StateNextLocal WbRobRetained CsrPathRowHistory.
Definition intact (s:nat->IFF) r p :=
 let st:=fst(s p) in let next:=fst(s(S p)) in
 (RobRecover.repair st -> RobRecover.in_window st) /\
 (forall n, reserved next n -> WbRobEdge.replaced st n=true ->
    StateNextRat.rename st r<>recorded_tag next n).
Lemma excluded init env s d k r q :
 DutTrace.legal init env s k -> 0<r<32 -> (d<=q<k)%nat ->
 Done.count (fst(s d))=0 -> SpecCommit.quiet env s r d (Nat.pred k) ->
 (forall p,(d<=p<q)%nat -> intact s r p) ->
 forall n, reserved (fst(s q)) n -> recorded_tag (fst(s q)) n<>StqDataArch.tag_at (fst(s k)) r.
Proof.
 intros L B Q E R. induction q as [|q IH];intros A n Res.
 - assert (d=O) by lia. subst d. destruct Res as [[_ [W _]] _].
   unfold StateNextLocal.in_window in W. rewrite E in W. pose proof (Z.mod_pos_bound (Z.of_nat n - RobCursor.head (fst (s O))) 128 ltac:(lia));lia.
 - destruct (Nat.eq_dec d (S q)) as [->|D].
   + destruct Res as [[_ [W _]] _]. unfold StateNextLocal.in_window in W. rewrite E in W.
     pose proof (Z.mod_pos_bound (Z.of_nat n - RobCursor.head (fst (s (S q)))) 128 ltac:(lia));lia.
   + destruct (A q ltac:(lia)) as [G P].
     pose proof (prefix _ _ _ _ (S q) L ltac:(lia)) as U.
     destruct (WbRobEdge.replaced (fst(s q)) n) eqn:M.
     * destruct k as [|k];[lia|]. rewrite (StqFastMap.architectural _ _ _ _ _ L B).
       rewrite (SpecCommit.preserved env s r k q ltac:(lia) (fun p Y=>R p ltac:(lia))).
       rewrite (new_tag _ _ _ _ _ U B). exact (not_eq_sym (P n Res M)).
     * destruct (StateNextLocal.previous _ _ _ _ _ U
          (RobSurvivor.survivor _ _ _ _ U (fun _=>G)) Res M) as [Y Z].
       rewrite Z. exact (IH ltac:(lia) (fun p T=>A p ltac:(lia)) n Y).
Qed.
Import StqDataForward.
Definition counted env s j k a :=
 (StateNextCounterPort.count (fst(s k)) a<>0 \/
    (CsrPathIqRatAlign.aligned env s k /\ CsrPathIqRatAlign.no_wrap env s k) \/
    (StqFastTypeQPlain.no_atomic s k /\ CsrPathIqLimitReach.separated env s k)) /\
 (forall q,(j<=q<=max j (Nat.pred (Nat.pred k)))%nat -> forall n, StateNextLocal.reserved (fst(s q)) n ->
   CsrPathIqPool.separated env s q n).
Lemma sufficient init env s j k a :
 DutTrace.legal init env s k -> (0<j<k)%nat ->
 (forall q,(j<=q<k)%nat -> CsrPathRowHistory.running env s q) ->
 StqFastTypeQPlain.no_atomic s k -> counted env s j k a.
Proof.
 intros L J R N. pose proof (FrontRetired.pending _ _ _ _ L N) as P.
 pose proof (CsrPathIqPtrFinish.once _ _ _ _ L N P) as G.
 split.
 - right;right. exact (conj N (CsrPathIqOncePool.separated _ _ _ _ L N P G)).
 - intros q Q n Res. exact (CsrPathIqOncePool.reserved _ _ _ _ L N P G q n ltac:(lia)
     (proj1 (R q ltac:(lia))) Res (CsrPathIqLiveFinish.live _ _ _ _ _ (prefix _ _ _ _ q L ltac:(lia))
      ltac:(intros x i U;apply N;lia) ltac:(intros x U;apply P;lia) Res)).
Qed.
Definition serial env s j k r a :=
 ((counted env s j k a \/ StqFastTypeQPlain.no_atomic s k) \/
  forall t m,WbRobNonzero.allocated_lane s k (RobPhysical.index (fst(s k)) O) t m ->
    forall p,(S t<=p<max j (Nat.pred (Nat.pred k)))%nat -> intact s r p) /\
 (StqFastTypeQPlain.no_atomic s k \/
  forall q,(j<=q<=max j (Nat.pred (Nat.pred k)))%nat -> StateNextLocal.issuer (fst (s q))) /\
 StqFastTypeQBFwdFree.selected (fst(s j)) a.
Lemma secure init env s k h r :
 DutTrace.legal init env s k -> DutTrace.signal (env k) reset_n_id 1 1 ->
 CsrPathWindow.live s h k -> CsrPathLink.unflushed s h k -> 0<r<32 ->
 let a:=StqDataArch.tag_at (fst(s k)) r in let j:=CsrNormalSlotHistory.last_load s h in
 a<>0 -> serial env s j k r a ->
 fast (fst(s j)) a=false /\
 (forall q,(j<=q<Nat.pred k)%nat -> CsrPathIqByAccount.distinct (fst(s q)) a).
Proof.
 intros L U V W B a j N [A [I G]].
 destruct (CsrPathIqVersionQuiet.interval _ _ _ _ _ L U V W) as (J&t&m&D&T&E&R&Stall&Q).
 fold j in J,T.
 assert (X:forall q,(j<=q<=max j (Nat.pred (Nat.pred k)))%nat -> CsrPathIqByAccount.distinct (fst(s q)) a).
 { intros q F. split.
   { destruct I as [N0|I];[exact (CsrPathIqLoadMatch.issue _ _ _ _ q L N0 ltac:(lia))|exact (I _ F)]. } destruct A as [C|C].
   - assert (C0:counted env s j k a) by (destruct C as [C|C];[exact C|exact (sufficient _ _ _ _ _ _ L J ltac:(intros;apply R;lia) C)]).
     assert (Pos:CsrPathIqPoolCount.positive env s j k a).
     { destruct C0 as [G0 Y]. split;[|exact Y].
       destruct G0 as [G0|G0];[exact G0|].
       refine (CsrPathIqRatExact.nonzero _ _ _ _ _ L ltac:(lia) B _ N).
       destruct G0 as [[Align Wrap]|[No Sep]].
       - exact (CsrPathIqRatAlign.history _ _ _ _ L Align Wrap).
       - exact (CsrPathIqLimitReach.history _ _ _ _ L No (FrontRetired.pending _ _ _ _ L No) Sep). }
     exact (CsrPathIqPoolCount.absent _ _ _ j _ a L J ltac:(intros;apply Stall;lia)
         ltac:(intros;apply R;lia) Pos q F).
   - apply (excluded _ _ _ (S t) _ _ q L B ltac:(lia) E (Q r)).
     intros p Y. apply (C _ _ D);lia. }
 split;[|intros;apply X;lia].
 destruct (fast _ _) eqn:P;[exfalso|reflexivity].
 unfold fast in P. apply existsb_exists in P as (c&H&K).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ j L ltac:(lia))) as [e H0].
 destruct (R j ltac:(lia)) as (_&F&O1).
 destruct (StqFastTypeQBFwdFree.issued _ _ _ _ H0 O1 F G H K) as [n Y].
 pose proof (or_introl Y:StateNextProducer.issued _ _ _ _) as Iss.
 destruct (X j ltac:(lia)) as [Own Diff].
 destruct (Own _ _ _ Iss N) as (Z&M&Tag).
 refine (Diff n _ Tag).
 exact (conj (conj (StateNextProducer.bound _ _ _ _ Iss) (conj Z M)) (fun C=>N (eq_trans (eq_sym Tag) C))).
Qed.
End CsrPathIqReserved.
