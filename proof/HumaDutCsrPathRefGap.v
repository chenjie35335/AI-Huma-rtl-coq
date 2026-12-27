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
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutPrf.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStateNextCounterPort HumaDutStateNextReusedTag.
From Huma Require Import HumaDutCsrPathRefPins HumaDutExDivTrace.
From Huma Require Import HumaDutCsrPathRefEdge HumaDutStateNextPushPayload.
From Huma Require Import HumaDutCsrPathRefVolume.
From Huma Require Import HumaDutCsrPathRefBudget.
From Huma Require Import HumaDutStateNextPoolHistory HumaDutStateNextPushEvent.
Module CsrPathRefGap.
Import CsrPathRefEdge CsrPathRefVolume StateNextPushPayload StateNextPoolHistory WbRobRetained.
Definition untouched st v i:=Reclaim.enabled st i=true -> (Prf.preg st i=v <-> released st i=v).
Definition quiet st v a b:= forall i,(a<=i<b)%nat -> untouched st v i.
Definition gap (s:nat->IFF) q j i v:=
 (forall u,(q<u<j)%nat -> quiet (fst(s u)) v O 8) /\ quiet (fst(s j)) v O i.
Definition guarded env (s:nat->IFF) q j i v a:=
 gap s q j i v /\
 (write_back env s a v q -> forall h,StateNextPushEvent.action (fst(s q)) h a v -> quiet (fst(s q)) v (S h) 8).
Lemma unchanged st v a b:(a<=b)%nat -> quiet st v a b -> refs st v b=refs st v a.
Proof.
 induction 1 as [|b B IH];intro Q;[reflexivity|].
 pose proof (Q b ltac:(lia)) as F. unfold untouched in F.
 specialize (IH ltac:(intros i I;apply Q;lia)).
 pose proof (CsrPathRefVolume.step st b v) as E. unfold state in E.
 rewrite E,IH. destruct (Reclaim.enabled st b) eqn:A;[|lia].
 specialize (F eq_refl).
 destruct (Z.eqb_spec (Prf.preg st b) v),(Z.eqb_spec (released st b) v);intuition lia.
Qed.
Lemma transfer init env s q j v:DutTrace.legal init env s j -> (q<j)%nat -> 0<=v<128 ->
 StateNextCounterPort.count (fst(s(S q))) v=0 ->
 (forall u,(q<u<j)%nat -> ExDivTrace.rst env u=true) ->
 (forall u,(q<u<j)%nat -> quiet (fst(s u)) v O 8) ->
 StateNextCounterPort.count (fst(s j)) v=0.
Proof.
 induction j as [|j IH];intros L J V C R A;[lia|].
 destruct (Nat.eq_dec q j) as [->|N];[exact C|].
 pose proof (CsrPathRefEdge.tick _ _ _ _ (Z.to_nat v) L ltac:(lia)) as E.
 rewrite (R j ltac:(lia)),Z2Nat.id,(unchanged _ _ O 8 ltac:(lia) (A j ltac:(lia))) in E by lia.
 change (refs (fst(s j)) v O) with (state (fst(s j)) O v) in E. rewrite CsrPathRefBudget.at_start in E.
 rewrite (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) V C ltac:(intros;apply R;lia) ltac:(intros;apply A;lia)) in E.
 exact E.
Qed.
Lemma zero init env s q j i v p a:DutTrace.legal init env s j -> (p<=j)%nat ->
 0<=a<128 -> 0<=v<128 -> v<>0 -> last env s a v p q ->
 (forall u,(q<u<j)%nat -> ExDivTrace.rst env u=true) ->
 guarded env s q j i v a -> refs (fst(s j)) v i=0.
Proof.
 intros L P A V X (Q&B&_) R [[U Y] W].
 rewrite (unchanged _ _ _ _ ltac:(apply Nat.le_0_l) Y).
 change (state (fst(s j)) O v=0). rewrite CsrPathRefBudget.at_start.
 refine (transfer _ _ _ q _ _ L ltac:(lia) V _ R U).
 pose proof (prefix _ _ _ _ (S q) L ltac:(lia)) as K.
 pose proof (CsrPathRefEdge.tick _ _ _ _ (Z.to_nat v) K ltac:(lia)) as E.
 rewrite Z2Nat.id in E by lia. rewrite E.
 destruct B as [[Z T]|D].
 - rewrite Z. unfold CsrPathRefPins.seed. destruct (a<?95);[|contradiction].
   rewrite (proj2 (Nat.ltb_ge (Z.to_nat v) 33) ltac:(lia)). reflexivity.
 - pose proof (DutEdge.previous _ _ _ _ K) as O.
   destruct (proj1 (StateNextPushEvent.write_iff _ _ _ _ _ _ O A) D) as (Z&h&F).
   pose proof (W D h F) as G. destruct F as (H&M&_&F).
   rewrite Z,(unchanged _ _ _ _ H G).
   pose proof (proj2 (proj1 (StateNextReusedTag.on_trace _ _ _ _ h O H) M)) as T. cbv zeta in T.
   rewrite F in T. unfold refs. rewrite T,Z.sub_diag;reflexivity.
Qed.
End CsrPathRefGap.
