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
From Huma Require Import HumaDutStqFastTypeQBSpan HumaDutPc HumaDutStateNextOnehot HumaDutStateNextBalance HumaDutMatchFtqLogic HumaDutSelect HumaDutPack.
From Huma Require Import HumaDutStqFastTypeQBBlocked .
From Huma Require Import HumaDutStqFastTypeQBFireRoute HumaDutExLoadBits HumaDutCapture.
From Huma Require Import HumaDutStqFastTypeQBLaneDrop HumaDutMatchPath.
Module StqFastTypeQBLaneOrder.
Import Frame NativeStore LoadLogic RobTally MatchPipeEdge MatchReplay MatchDecodeBus
 StqFastTypeQBTime StqFastTypeQBValid StqFastTypeQBBlocked StqFastTypeQBFireRoute.
Lemma decoded_before env s j t : decode_time env s (S j)=Some t -> (t<j)%nat ->
 take_decode (fst (s j))=false /\ decode_time env s j=Some t.
Proof.
 cbn [decode_time]. unfold at_cycle. destruct (powered _);[|discriminate].
 destruct (take_decode _);intros T U;[inversion T;lia|auto].
Qed.
Lemma renamed_before env s j t : rename_time env s (S j)=Some t ->
 (t<j)%nat /\ (if take_rename (fst (s j)) then decode_time env s j else rename_time env s j)=Some t.
Proof.
 cbn [rename_time]. unfold at_cycle. destruct (powered _);[|discriminate].
 destruct (take_rename _);intro E;split;try assumption;[eapply decode_bound|eapply rename_bound];exact E.
Qed.
Lemma exhausted start env s j b i t :
 DutTrace.legal start env s j -> (i<=b<8)%nat -> offer (fst (s j)) b=true ->
 rename_time env s j=Some t -> decode_time env s j=Some t -> valid (fst (s j)) i=true -> False.
Proof.
 intros L I. induction j as [|j IH];intros A R T V;[discriminate R|].
 destruct (renamed_before _ _ _ _ R) as [E R0]. destruct (decoded_before _ _ _ _ T E) as [D T0].
 destruct (StqFastTypeQBAlive.prior _ _ _ _ i L ltac:(lia) V) as (_&_&_&V0). rewrite D in V0.
 pose proof (DutEdge.previous _ _ _ _ L) as J.
 destruct (take_rename (fst (s j))) eqn:M.
 - pose proof (StqFastTypeQBFireRoute.fresh _ _ _ _ b L ltac:(lia) A M) as F.
   destruct (proj1 (andb_true_iff _ _) F) as [_ G]. apply negb_true_iff in G.
   destruct (Frame.at_edge _ _ _ _ J) as [d H].
   pose proof (StqFastTypeQBBlocked.earlier H i b I G) as X.
   pose proof (StqFastTypeQBLaneDrop.emptied _ _ _ _ i L ltac:(lia) V D) as Y.
   unfold sent,permit in Y. rewrite M,X,V0 in Y. discriminate Y.
 - destruct (offered_before _ _ _ _ b L ltac:(lia) A) as [_ F]. rewrite M in F.
   exact (IH J F R0 T0 V0).
Qed.
Lemma exhausted_later start env s j b a i t :
 DutTrace.legal start env s j -> (i<=b<8)%nat -> offer (fst (s a)) b=true ->
 rename_time env s a=Some t -> (a<=j)%nat -> decode_time env s j=Some t -> valid (fst (s j)) i=true -> False.
Proof.
 intros L I A R J. pose proof (rename_bound _ _ _ _ R) as U. revert L.
 induction J as [|j B IH];intros L T V.
 - exact (exhausted _ _ _ _ _ _ _ L I A R T V).
 - destruct (decoded_before _ _ _ _ T ltac:(lia)) as [D T0].
   destruct (StqFastTypeQBAlive.prior _ _ _ _ i L ltac:(lia) V) as (_&_&_&V0). rewrite D in V0.
   exact (IH (DutEdge.previous _ _ _ _ L) T0 V0).
Qed.
Lemma active_offer start env s j b :
 DutTrace.legal start env s j -> RobEnqueue.active (fst (s j)) b -> offer (fst (s j)) b=true.
Proof.
 intros L [I T]. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 exact (proj1 (proj1 (RobOffers.eligible d _ H b I T))).
Qed.
Lemma after_dispatch start env s j b a i t :
 DutTrace.legal start env s j -> RobEnqueue.active (fst (s a)) b -> (i<=b)%nat ->
 rename_time env s a=Some t -> (a<j)%nat -> rename_time env s j=Some t -> offer (fst (s j)) i=true -> False.
Proof.
 intros L A I R J. pose proof (MatchPath.earlier _ _ _ _ a L ltac:(lia)) as LA.
 pose proof (active_offer _ _ _ _ _ LA A) as O. pose proof (proj1 A) as B.
 revert L. induction j as [|j IH];[lia|]. intros L T V.
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (renamed_before _ _ _ _ T) as [_ T0]. destruct (offered_before _ _ _ _ i L ltac:(lia) V) as [_ V0].
 destruct (take_rename (fst (s j))) eqn:D.
 - exact (exhausted_later _ _ _ _ b a i t P ltac:(lia) O R ltac:(lia) T0 V0).
 - destruct (Nat.eq_dec a j) as [E|E];[subst j|exact (IH ltac:(lia) P T0 V0)].
   destruct (Frame.at_edge _ _ _ _ P) as [d H].
   assert (Y:take (fst (s a)) i=true).
   { destruct (Nat.eq_dec i b);[subst;exact (proj2 A)|].
     rewrite (RobEnqueue.prefix _ _ H b A i ltac:(lia)). exact V0. }
   rewrite (StateNextUnique.held _ _ _ _ i L ltac:(lia) D (or_intror Y)) in V. discriminate V.
Qed.
Theorem order start env s a b j i t :
 DutTrace.legal start env s j -> RobEnqueue.active (fst (s a)) b -> RobEnqueue.active (fst (s j)) i ->
 rename_time env s a=Some t -> rename_time env s j=Some t -> (a<j)%nat -> (b<i)%nat.
Proof.
 intros L A I R T J. destruct (Nat.lt_ge_cases b i);[lia|].
 exfalso. exact (after_dispatch _ _ _ _ b a i t L A ltac:(lia) R J T (active_offer _ _ _ _ _ L I)).
Qed.
End StqFastTypeQBLaneOrder.
