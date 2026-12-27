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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained HumaDutStateNextPoolHistory HumaDutStateNextWindow
 HumaDutCsrPathIqOnceGate HumaDutCsrPathIqOnceBirth HumaDutCsrPathIqMoveOnly HumaDutCsrPathIqMoveIdle
 HumaDutStateNextLocal HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited HumaDutStateNextArray
 HumaDutStateNextCounterPort HumaDutCsrPathIqAfterLast HumaDutCsrPathIqOncePool HumaDutCsrPathIqPtrFinish
 HumaDutCsrPathRefEdge HumaDutCsrPathRefGap HumaDutExDivTrace HumaDutEdge HumaDutFrontRetired HumaDutBus.
Import Bus.
From Huma Require Import HumaDutCsrPathIqAfterClear HumaDutCsrPathIqLimitReach HumaDutCsrPathIqRatExact
 HumaDutStqDataArch HumaDutStqFastMap HumaDutStateNextTimeline HumaDutStateNextCondition HumaDutStateNextProducer
 HumaDutArbResults HumaDutPrf HumaDutStateNextStep LatestVisibleWrite.
From Huma Require Import HumaDutCsrPathIqLoadMatch.
Module CsrPathIqAfterDisjoint.
Import StateNextStep StateNextCondition WbRobRetained StateNextLocal StateNextTimeline.
Theorem absent init env s j n r:
 DutTrace.legal init env s (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
 DutTrace.signal (env (S j)) reset_n_id 1 1 ->
 StqFastTypeQPlain.no_atomic s (S j) -> (0<j)%nat ->
 reserved (fst(s j)) n -> 0<r<32 ->
 StqDataArch.tag_at (fst(s(S j))) r<>recorded_tag (fst(s j)) n.
Proof.
 intros L V U N J R B E.
 pose proof (FrontRetired.pending _ _ _ _ L N) as P.
 pose proof (CsrPathIqOncePool.separated _ _ _ _ L N P (CsrPathIqPtrFinish.once _ _ _ _ L N P)) as Sep.
 pose proof (CsrPathIqLimitReach.history _ _ _ _ L N P Sep) as H.
 apply (CsrPathIqRatExact.nonzero _ _ _ _ r L ltac:(lia) B H ltac:(rewrite E;exact (proj2 R))).
 rewrite E. exact (CsrPathIqAfterClear.clear _ _ _ _ _ L V U N J R).
Qed.
Theorem distinct init env s j:
 DutTrace.legal init env s (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
 DutTrace.signal (env (S j)) reset_n_id 1 1 ->
 StqFastTypeQPlain.no_atomic s (S j) -> (0<j)%nat -> StateNextLocal.distinct (fst(s j)).
Proof.
 intros L V U N J n Res r i B W _.
 pose proof (absent _ _ _ _ _ _ L V U N J Res B) as D.
 rewrite (StqFastMap.architectural _ _ _ _ _ L B) in D.
 unfold last_tag in D. cbn [newest latest] in D. unfold rename_event at 1 in D.
 unfold word at 1 in D. rewrite (proj2 V) in D.
 destruct j as [|j];[lia|].
 change (match option_map (Prf.preg (fst(s(S j)))) (StateNextCondition.winner (fst(s(S j))) r) with
     | Some v => v | None => last_tag env s r j end <> recorded_tag (fst(s(S j))) n) in D.
 rewrite W in D. exact D.
Qed.
Lemma quiet start env s k r :
 DutTrace.legal start env s (S (S k)) -> DutTrace.signal (env (S (S k))) reset_n_id 1 1 ->
 DutTrace.signal (env (S k)) reset_n_id 1 1 ->
 StqFastTypeQPlain.no_atomic s (S (S k)) -> issuer (fst(s(S k))) -> 0<r<32 ->
 let a:=StqDataArch.tag_at (fst (s (S (S k)))) r in
 a<>0 -> ArbResults.results (fst (s (S k))) a=[].
Proof.
 intros L U V N Issue B a NZ.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (ArbResults.results (fst (s (S k))) a) as [|z zs] eqn:Y;[reflexivity|].
 exfalso. destruct (StateNextProducer.origin _ _ _ _ a z P NZ ltac:(rewrite Y;left;reflexivity)) as [n Send].
 destruct (Issue _ _ _ Send NZ) as [W [G T]].
 assert (Q:reserved (fst (s (S k))) n).
 { split;[exact (conj (StateNextProducer.bound _ _ _ _ Send) (conj W G))|intro H;exact (NZ (eq_trans (eq_sym T) H))]. }
 exact (absent _ _ _ _ _ _ L V U N ltac:(lia) Q B (eq_sym T)).
Qed.
Definition discipline (s:nat->IFF) k :=
 StqFastTypeQPlain.no_atomic s k \/
 ((forall p,(S (S p)<=k)%nat -> step (fst (s p)) (fst (s (S p)))) /\
 issuer (fst (s (Nat.pred k))) /\ StateNextLocal.distinct (fst (s (Nat.pred k)))).
Lemma protected start env s k r :
 DutTrace.legal start env s (S (S k)) -> DutTrace.signal (env (S (S k))) reset_n_id 1 1 ->
 DutTrace.signal (env (S k)) reset_n_id 1 1 ->
 discipline s (S (S k)) -> 0<r<32 ->
 let a:=StqDataArch.tag_at (fst (s (S (S k)))) r in
 a<>0 -> ArbResults.results (fst (s (S k))) a=[].
Proof.
 intros L U V [N|(St & Issue & Diff)] B a NZ.
 { exact (quiet _ _ _ _ _ L U V N (CsrPathIqLoadMatch.issue _ _ _ _ (S k) L N ltac:(lia)) B NZ). }
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (ArbResults.results (fst (s (S k))) a) as [|z zs] eqn:Y;[reflexivity|].
 exfalso. destruct (StateNextProducer.origin _ _ _ _ a z P NZ ltac:(rewrite Y;left;reflexivity)) as [n Send].
 destruct (Issue _ _ _ Send NZ) as [W [G T]].
 assert (Q:reserved (fst (s (S k))) n).
 { split;[exact (conj (StateNextProducer.bound _ _ _ _ Send) (conj W G))|intro H;exact (NZ (eq_trans (eq_sym T) H))]. }
 pose proof (disjoint _ _ _ _ _ _ P V (fun p H=>St p ltac:(lia)) Q B) as D.
 apply (advance _ _ _ _ _ _ L V U Diff Q B D).
 exact (eq_trans (eq_sym (StqFastMap.architectural _ _ _ _ _ L B)) (eq_sym T)).
Qed.
End CsrPathIqAfterDisjoint.
