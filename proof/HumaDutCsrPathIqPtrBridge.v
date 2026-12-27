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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathFreeFire.

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutCsrPathIqVersionWriter
 HumaDutCsrPathIqSampled HumaDutStqFastTypeQBOrder HumaDutExDivTrace HumaDutReclaim HumaDutRobFlags.
From Huma Require Import HumaDutCsrPathFreeClaim.

From Huma Require Import HumaDutCsrPathFreeFire HumaDutRobDoneTally HumaDutRobDoneHistory.
From Huma Require Import HumaDutCsrPathFreeCursor.
From Huma Require Import HumaDutCsrPathIqFillVacated HumaDutStqFastTypeQBNoKill HumaDutRobDoneSpan
 HumaDutRobMask.
From Huma Require Import HumaDutCsrPathIqPtrUsed.
Import CsrPathFreeFire CsrPathFreeClaim CsrPathIqOrdered CsrPathIqVersionWriter WbRobRetained
 StqFastTypeQBOrder CsrPathIqPtrUsed CsrPathIqFillVacated StqFastTypeQBNoKill.
From Huma Require Import HumaDutCsrPathIqPtrLast.
Import CsrPathIqPtrLast.
Module CsrPathIqPtrBridge.
Lemma bound init env s j i:DutTrace.legal init env s j -> CsrPathIqOrdered.retired s j i -> (i<8)%nat.
Proof. intros L A. destruct (Frame.at_edge _ _ _ _ L) as [g H].
 destruct (RobSpan.spec _ _ H) as [Z Q]. destruct A;lia. Qed.
Lemma lane env s j i p m:writer env s j i p m -> (m<8)%nat.
Proof. intros (t&d&G&_). exact (proj1 (proj1 (proj2 G))). Qed.
Lemma advance st i st' m:front st i=stage st' m -> alloc st i=used st' m ->
 front st (S i)=stage st' (S m).
Proof.
 unfold front,stage. intros A B. cbn [RobTally.tally]. rewrite B,!Z.add_assoc.
 rewrite <- Z.add_mod_idemp_l by lia. rewrite A,Z.add_mod_idemp_l by lia. reflexivity.
Qed.
Lemma unchanged st r i:(r<=i)%nat -> (forall y,(r<=y<i)%nat -> alloc st y=false) -> front st r=front st i.
Proof.
 intros A. induction A as [|i A IH];[reflexivity|]. intro B. rewrite (IH ltac:(intros;apply B;lia)).
 unfold front. cbn [RobTally.tally]. rewrite B, Z.add_0_r;[reflexivity|lia].
Qed.
Lemma bridge init env s j r k i:DutTrace.legal init env s k ->
 (j<=k)%nat -> (j=k -> (r<=i)%nat) -> (r<=8)%nat -> (i<=8)%nat ->
 (forall x,(j<=x<k)%nat -> ExDivTrace.rst env x=true) ->
 (forall x y,(j<=x<=k)%nat -> (y<8)%nat -> (x=j -> (r<=y)%nat) -> (x=k -> (y<i)%nat) ->
   alloc (fst(s x)) y=false) -> front (fst(s j)) r=front (fst(s k)) i.
Proof.
 intros L K. revert i L. induction K as [|k K IH]; intros i L Ord R I P A.
 - apply unchanged;[auto|intros y Y;apply A;lia].
 - pose proof (DutEdge.previous _ _ _ _ L) as Lk.
   rewrite (IH 8%nat Lk ltac:(lia) R ltac:(lia) ltac:(intros;apply P;lia) ltac:(intros;apply A;lia)).
   transitivity (front (fst(s(S k))) O).
   + destruct (Frame.at_edge _ _ _ _ Lk) as [g H]. unfold front.
     rewrite (CsrPathFreeCursor.step _ _ _ _ L),(P k ltac:(lia)),(CsrPathFreeCursor.advanced _ _ H),
        Z.add_0_r,Z.mod_mod;[reflexivity|lia].
   + apply unchanged;[lia|intros y Y;apply A;lia].
Qed.
Lemma gap init env s k i p m q b j r:
 DutTrace.legal init env s k -> RobHistory.redirects env s k ->
 CsrPathIqOrdered.retired s k i -> writer env s k i p m ->
 quiet s q b p m -> (q<j<=k)%nat -> (j=k -> (r<=i)%nat) -> (r<=8)%nat ->
 safe env s (S q) p ->
 (forall v l x c,(j<=v<=k)%nat -> (v=j -> (r<=l)%nat) ->
   CsrPathIqOrdered.retired s v l -> writer env s v l x c -> younger q b x c) ->
 front (fst(s j)) r=front (fst(s k)) i.
Proof.
 intros L D A W Q T R M S0 B. pose proof (bound _ _ _ _ _ L A) as I.
 eapply bridge;[exact L|lia|assumption|assumption|lia| |].
 - intros x X. destruct (Nat.lt_ge_cases x p);[exact (proj1 (S0 x ltac:(lia)))|].
   apply Z.eqb_eq. apply (proj2 (CsrPathIqSampled.active _ _ _ _ _ _ _ L D A W));lia.
 - intros v l V U V1 V2. destruct (alloc (fst(s v)) l) eqn:E;[|reflexivity].
   pose proof (WbRobRetained.prefix _ _ _ _ v L ltac:(lia)) as Lv.
   destruct (fresh _ _ _ _ _ Lv ltac:(lia) U E) as (x&c&Y&X).
   assert (G:CsrPathIqOrdered.retired s v l).
   { destruct (Frame.at_edge _ _ _ _ Lv) as [d H]. split;[lia|].
     unfold alloc,Reclaim.enabled in E.
     rewrite (RobFlags.evaluate _ _ H _ _ U (RobFlags.checked _ U)),(RobMask.mask_bit _ _ H _ U) in E.
     unfold RobFlags.allowed in E.
     apply (proj1 (proj2 (RobSpan.spec _ _ H) l)).
     destruct (RobFlags.retire (fst(s v)) l) eqn:Z;[exact (proj1 (Z.eqb_eq _ _) Z)|discriminate]. }
   pose proof (CsrPathIqOrdered.earlier init env s v l k i x c p m L D ltac:(unfold younger;lia) G A Y W) as J.
   rewrite (Q _ _ (lane _ _ _ _ _ _ Y) (B v l x c V V1 G Y) J) in X. discriminate.
Qed.
End CsrPathIqPtrBridge.
