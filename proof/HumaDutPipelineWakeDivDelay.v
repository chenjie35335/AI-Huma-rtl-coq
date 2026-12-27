From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExDiv.

From Huma Require Import HumaDutExDivTrace HumaDutStqFastTypeQBHeldDiv.

From Huma Require Import HumaDutNpcDeepLdIqLong HumaDutWbRobRetained HumaDutStqFastTypeQBHeldSlow.
Module PipelineWakeDivDelay.
Import ExDiv WbRobRetained.
Definition count (s:nat->IFF) c j:= Z.to_nat (word (fst(s j)) (id (cnt c))).
Lemma counter init env s j c : DutTrace.legal init env s (S j) -> checks c ->
 (flag (fst(s j)) (id (done c))=true -> count s c j=O) /\
 (flag (fst(s(S j))) (id (busy c))=true ->
 count s c (S j)=if flag (fst(s j)) (id (accept c)) then 15%nat else Nat.pred (count s c j)).
Proof.
 intros L C.
 destruct (ExDivTrace.timing _ _ _ _ L) as (d&H&U&R&Y).
 destruct (control _ _ H c _ _ StqFastTypeQBHeldDiv.dummy (DC.load StqFastTypeQBHeldDiv.dummy)
   (0,0) C U Y) as [D [F [_ [Q T]]]].
 unfold count,ExDivTrace.st in *. rewrite D,F,Q,T.
 split.
 - unfold DC.complete. intro X. apply andb_true_iff in X as [_ X]. apply Nat.eqb_eq in X. exact X.
 - intro B. apply andb_true_iff in B as [X _]. rewrite X. reflexivity.
Qed.
Lemma latency init env s j q c : DutTrace.legal init env s (S j) -> checks c ->
 (q<j)%nat -> NpcDeepLdIqLong.admitted s j q c ->
 (forall y,(q<=y<j)%nat -> flag (fst(s(S y))) (id (busy c))=true) ->
 flag (fst(s j)) (id (done c))=true -> (q+16<=j)%nat.
Proof.
 intros L C Q [A B] Busy D.
 assert (E:forall y,(q<y<=j)%nat -> (q+16<=y+count s c y)%nat).
 { induction y as [|y IH];[lia|]. intro Y.
   rewrite (proj2 (counter _ _ _ y c (prefix _ _ _ _ (S y) L ltac:(lia)) C) (Busy y ltac:(lia))).
   destruct (Nat.eq_dec y q) as [->|X].
   - rewrite A. lia.
   - rewrite (B y ltac:(lia)). specialize (IH ltac:(lia)). lia. }
 specialize (E j ltac:(lia)). rewrite (proj1 (counter _ _ _ _ _ L C) D) in E. lia.
Qed.
Theorem delayed init env s j u p : DutTrace.legal init env s (S j) -> (u=1 \/ u=3)%nat ->
 StqFastTypeQBHeldSlow.slow (fst(s j)) u -> NpcDeepLdIqLong.chrono s j u p -> (p+17<=j)%nat.
Proof.
 intros L U D [_ [(q&Q&_&A) B]].
 destruct U as [->| ->].
 - pose proof (latency _ _ _ _ q _ L checked0 (proj2 Q) A ltac:(intros;apply B;lia) D). lia.
 - pose proof (latency _ _ _ _ q _ L checked1 (proj2 Q) A ltac:(intros;apply B;lia) D). lia.
Qed.
End PipelineWakeDivDelay.
