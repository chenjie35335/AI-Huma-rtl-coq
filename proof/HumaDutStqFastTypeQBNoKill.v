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
Module StqFastTypeQBNoKill.
Import Frame NativeStore Bus LoadLogic ReadZero ResetOffers ResetRename RobTally StateNextOnce.
Import StqFastTypeQBValid MatchDecodeBus MatchPipeEdge MatchReplay.
Definition steady st:=flag st 89879=false /\ flag st 236994=false.
Lemma enabled d st : observed d st ->
 PhysicalGuard.read d st 7227 (negb (flag st 89879 || flag st 236994)).
Proof.
 intro H. pose proof (CsrIrq.lor _ _ H 53563 288 68 89879 236994 _ _
  ltac:(vm_compute;reflexivity) (tap_bit d st H 89879 287 110 ltac:(vm_compute;auto))
  (tap_bit d st H 236994 849 1022 ltac:(vm_compute;auto))) as Q.
 assert (E:drives (L 7227 295 59) 1 (VExprUniOp VUniNot (node 53563))) by (vm_compute;reflexivity).
 apply (compute _ _ H _ _ _ _ _ _ E). unfold ev,RV.resize,RV.cast,node.
 cbn [evalExpr]. unfold PhysicalGuard.read in Q. rewrite Q.
 destruct (flag _ _ || _);reflexivity.
Qed.
Lemma blocked d st i l :observed d st -> (i<8)%nat ->
 nth_error rows (7-i)=Some l ->
 PhysicalGuard.read d st 2 true -> flag st (id (final l))=true -> steady st.
Proof.
 intros H I InL R P.
 pose proof (proj1 (forallb_forall _ _) ResetOffers.checked _ (nth_error_In _ _ InL)) as X.
 unfold verify in X. do 8 rewrite andb_true_iff in X.
 destruct X as [[[[[[[[L M] A] B] U] V] T] S] Z].
 pose proof (NpcNextCache.cache_ok ResetOffers.mask cells) as C.
 pose proof (wire_ok _ C _ _ T) as W. cbn [page idx id] in W.
 pose proof (tap_bit _ _ H (mux l) 525 (mux_row l)
  ltac:(unfold located;rewrite W;split;reflexivity)) as Y.
 pose proof (CsrIrq.land d st H _ _ _ _ _ _ _ (wire_ok _ C _ _ S) (enabled _ _ H) Y) as Gate.
 assert (Q:negb (flag st 89879 || flag st 236994)=true).
 { destruct (negb _) eqn:E;[reflexivity|].
   change (PhysicalGuard.read d st (gate l) false) in Gate.
   assert (D:flag st (id (final l))=false) by
    (apply (ReadRoute.bit_value d st);exact (RobHead.g d st H _ _ _ _ _ _ _ 0
      (wire_ok _ C _ _ Z) ltac:(lia) R ltac:(lia) ltac:(lia) Gate)).
   rewrite D in P. discriminate P. }
 apply negb_true_iff in Q. exact (proj1 (orb_false_iff _ _) Q).
Qed.
Lemma clear_path start env s j i :
 DutTrace.legal start env s (S j) -> (i<8)%nat -> offer (fst (s (S j))) i=true -> steady (fst (s j)).
Proof.
 intros L I V. pose proof (proj1 (offered_before _ _ _ _ _ L I V)) as P.
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]]. rewrite (StateNextOnce.capture _ _ _ H U _ I) in V.
 destruct (reset _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [f [B R]]. rewrite P in R.
 exact (blocked _ _ _ _ B I (proj1 (links _ I)) R V).
Qed.
Definition safe env (s:nat->IFF) t j :=
 forall x,(t<=x<j)%nat -> powered (env x)=true /\ steady (fst (s x)).
Lemma span env s t j : (t<=j)%nat -> safe env s t j -> powered (env j)=true ->
 steady (fst (s j)) -> safe env s t (S j).
Proof.
 intros T A B C x X. destruct (Nat.eq_dec x j);[subst;auto|apply A;lia].
Qed.
End StqFastTypeQBNoKill.
