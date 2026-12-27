From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchExtract.

From Huma Require Import HumaDutGprIqLayout HumaDutGprIqRead HumaDutGprIqStage HumaDutGprIqActive
 HumaDutGprOpIqRoute.

From Huma Require Import HumaDutCsrPathIqSrcFf HumaDutGprIqHistory.
From Huma Require Import HumaDutGprIqOrder HumaDutGprIqOneHot HumaDutCsrPathIqSrc HumaDutGprIqGrant HumaDutStqFastTypeQBHeldBefore HumaDutNpcDeepLdIqWakePins HumaDutNpcDeepLdIqWakeEdge HumaDutNpcDeepLdIqWakeBus.
Module NpcDeepLdIqWake.
Import WbRobRetained MatchExtract GprIqLayout GprIqStage CsrPathIqSrcFf NpcDeepLdIqWakePins
 NpcDeepLdIqWakeEdge NpcDeepLdIqWakeBus.
Definition tagoff (b:bool):=if b then 144 else 151.
Lemma held_at d st b i : observed d st -> (i<64)%nat ->
 tag b st i=cut (held st i) (tagoff b) 7.
Proof.
 intros H I. destruct (fields i I) as [T W]. symmetry.
 refine (MatchExtract.full d st (stored i) (tagoff b) 7 (id (addr b i)) H T _ ltac:(lia) _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ (width b i I)))).
 - destruct b;cbn [tagoff];lia.
 - rewrite W. destruct b;cbn [tagoff];lia.
 - destruct b;[exact (position i Tag2)|exact (position i Tag1)].
Qed.
Lemma reason init env s j i t b :
 DutTrace.legal init env s j -> GprIqHistory.bound s t j i ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 active (fst(s(S t))) i=true -> waiting b (fst(s j)) i=false ->
 incoming b (fst(s(S t))) i=false \/
 exists p,(S t<p<j)%nat /\ awakened (fst(s p)) (tag b (fst(s j)) i)=true.
Proof.
 induction j as [|j IH]; intros L B R A W;pose proof B as [T [I P]];[lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as Lj.
 rewrite (edge b init env s j i L I (StqFastTypeQBHeldBefore.power _ _ _ _ Lj (R j ltac:(lia)))) in W.
 destruct (Nat.eq_dec j (S t)) as [->|Z];[rewrite A in W;now left|].
 rewrite (P j ltac:(lia)) in W.
 destruct (Frame.at_edge _ _ _ _ Lj) as [d H].
 destruct (Frame.at_edge _ _ _ _ L) as [e G].
 assert (X:tag b (fst(s(S j))) i=tag b (fst(s j)) i).
 { rewrite (held_at _ _ _ _ G I),(held_at _ _ _ _ H I).
   pose proof (CsrPathIqSrc.step _ _ _ _ _ L I (R j ltac:(lia))) as C.
   rewrite (P j ltac:(lia)) in C. destruct b;[exact (C Tag2)|exact (C Tag1)]. }
 rewrite X. destruct (picked b (fst(s j)) i) eqn:E.
 - right. exists j. split;[lia|]. rewrite (select b _ _ _ H I) in E. exact E.
 - cbn [negb] in W. rewrite andb_true_r,orb_false_iff in W.
   assert (B0:GprIqHistory.bound s t j i) by (split;[lia|split;[exact I|intros;apply P;lia]]).
   destruct (IH Lj B0 ltac:(intros;apply R;lia) A (proj1 W))
    as [Y|(p&U&D)];[now left|right;exists p;split;[lia|assumption]].
Qed.
Theorem launch init env s t m j k b :
 DutTrace.legal init env s j ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 GprIqGrant.route s t m j k ->
 (exists i p,(i<64)%nat /\ GprOpIqRoute.owns (fst(s(S t))) m p /\ pick (fst(s(S t))) 1 (put i p)=1 /\
   incoming b (fst(s(S t))) i=false) \/
 exists q,(S t<q<j)%nat /\ awakened (fst(s q)) (cut (word (fst(s j)) k) (tagoff b) 7)=true.
Proof.
 intros L R (i&p&l&B&U&->&O&X&Y).
 pose proof B as [T [I _]].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 destruct (Frame.at_edge _ _ _ _ L) as [e J].
 pose proof (GprIqActive.fire _ _ _ _ H I (GprIqOrder.selected _ _ H _ _ I (proj1 O) X)) as A.
 destruct (reason init env s j i t b L B R A (issued b _ _ _ _ J U I Y)) as [Z|Z].
 - left. exists i,p. exact (conj I (conj O (conj X Z))).
 - right. rewrite (GprIqRead.read _ _ _ _ J U (GprIqOneHot.selected _ _ _ _ J U I Y)),<-(held_at _ _ _ _ J I). exact Z.
Qed.
End NpcDeepLdIqWake.
