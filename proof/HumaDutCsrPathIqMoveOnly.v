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

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchDecodeBus HumaDutRobDoneEnqueue.

From Huma Require Import HumaDutTrapLogic HumaDutReadRoute.

From Huma Require Import HumaDutResetOffers HumaDutNpcNextCache HumaDutRobDoneOffers.
From Huma Require Import HumaDutCsrPathFreeOffer.

From Huma Require Import HumaDutCsrPathFreeReq.
From Huma Require Import HumaDutCsrPathFreeFire.
From Huma Require Import HumaDutCsrPathWawPins.
From Huma Require Import HumaDutCsrPathWawReady HumaDutSpecMap.
From Huma Require Import HumaDutStqFastTypeQBDSample HumaDutCsrPathWawProducer HumaDutStqFastTypeQBDByBranch HumaDutStqFastTypeQBDLookup HumaDutStqFastTypeQBDByPins.
From Huma Require Import HumaDutGprPermitFlow HumaDutCsrPathOldLaunch HumaDutCsrPathOldLookup HumaDutCsrPathOldTree
 HumaDutStateNextInput HumaDutStateNextFresh HumaDutStqWrite HumaDutPc.
From Huma Require Import HumaDutStore HumaDutBus.
Import NativeStore Bus.
From Huma Require Import HumaDutStqFastTypeQBFireRoute HumaDutGuard HumaNative.
From Huma Require Import HumaDutCsrPathIqRatAlign HumaDutCsrPathIqRatCount HumaDutCsrPathIqRatFlow HumaDutCsrPathIqRatWriter
 HumaDutCsrPathIqPrepaid HumaDutCsrPathIqOrdered HumaDutCsrPathIqVersionWriter HumaDutCsrPathIqSampled HumaDutCsrPathIqDependency
 HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQBDVersion HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited
 HumaDutNpcDeepTagUnited HumaDutStateNextRetiredTag HumaDutExDivTrace HumaDutCsrPathIqVersion HumaDutCsrPathIqAmoTrace
 HumaDutCsrPathOldRelease HumaDutCsrPathIqByVersion HumaDutCsrPathOldMove HumaDutMoveShape HumaDutMoveFlow
 HumaDutCsrPathLimitArrival HumaDutReclaim HumaDutPrf HumaDutDest HumaDutRobFlags HumaDutStateNextPushPayload.
From Huma Require Import HumaDutCsrPathIqLimitOrigin HumaDutCsrPathExtraRat HumaDutCsrPathFreeClaim
 HumaDutCsrPathRefEdge HumaDutCsrPathIqRatExact HumaDutCsrPathRefBound HumaDutCsrPathRefReach HumaDutCsrPathRefSeed
 HumaDutCsrPathRefConserve HumaDutCsrPathSnapRepair HumaDutCsrPathExtraTag HumaDutCsrPathIqLimitDelta HumaDutCsrPathRefVolume.
From Huma Require Import HumaDutCsrPathIqMoveDisjoint HumaDutCsrPathIqLimitProtect HumaDutCsrPathIqLimitReach
 HumaDutCsrPathIqByBranch HumaDutCsrPathRefGap HumaDutStateNextPoolHistory HumaDutStateNextPushEvent.
From Huma Require Import HumaDutCsrPathIqMoveReal HumaDutStateNextReusedTag HumaDutGprPermit
 HumaDutCsrPathRefBudget HumaDutCsrPathMarkerOrigin HumaDutWbRobHistory HumaDutWbRobOwner
 HumaDutRobDonePort HumaDutRobDoneCursor HumaDutWbRobNonzero HumaDutStateNextWindow.
From Huma Require Import HumaDutCsrPathIqMoveGap HumaDutRobDonePhysical HumaDutStateNextSource HumaDutStateNextFree
 HumaDutStateNextLocal HumaDutStateNextArray HumaDutCsrPathIqPool HumaDutCsrPathFreeOrigin HumaDutCsrPathFreeTag.
Module CsrPathIqMoveOnly.
Import CsrPathMarkerOrigin CsrPathFreeClaim WbRobRetained StateNextPoolHistory StateNextWindow.
Definition retired env s k :=
 forall j,(0<j<k)%nat -> ExDivTrace.rst env j=true ->
 forall i,(i<8)%nat -> alloc (fst(s j)) i=true ->
 let v:=Prf.preg (fst(s j)) i in
 forall p a q,provenance env s j i v p a -> last env s a v p q ->
 CsrPathIqMoveReal.unique env s q j i v a.
Definition live env s j n :=
 let v:=recorded_tag (fst(s j)) n in
 forall t m p h u, WbRobNonzero.allocated_lane s j n t m ->
 StateNextSource.selected env s m t p -> StateNextInput.elim (fst(s p)) m=false ->
 StateNextFree.grant (fst(s p)) m v h ->
 let a:=address (fst(s p)) h in last env s a v p u ->
 CsrPathIqMoveReal.unique env s u j O v a.
Lemma interval init env s j n t m p a v q :
 DutTrace.legal init env s j -> ExDivTrace.rst env j=true ->
 (n<128)%nat -> recorded_tag (fst(s j)) n<>0 -> WbRobNonzero.allocated_lane s j n t m ->
 (p<=t)%nat -> MatchDecodeBus.powered (env p)=true ->
 (forall x,(p<x<=t)%nat -> MatchDecodeBus.powered (env x)=true) ->
 last env s a v p q -> forall u,(q<u<=j)%nat -> ExDivTrace.rst env u=true.
Proof.
 intros L R B NZ [[T [A U]] _] PS X H Q u I.
 destruct (Nat.eq_dec u j) as [->|Y];[exact R|].
 destruct (Nat.lt_trichotomy u p) as [D|[->|D]].
 - exact (proj1 (proj2 (proj2 Q) u ltac:(lia))).
 - exact X.
 - destruct (Nat.le_gt_cases u t) as [M|M];[apply H;lia|].
   apply (powered _ _ _ _ (prefix _ _ _ _ u L ltac:(lia))).
   destruct (Nat.eq_dec u (S t)) as [->|Z].
   + exact (proj1 (WbRobOwner.preserved _ _ _ _ _ _ L B T A U NZ)).
   + exact (proj2 (WbRobHistory.tags _ _ _ _ _ _ L T B U NZ) u ltac:(lia)).
Qed.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Hypothesis L:DutTrace.legal init env s k.
Hypothesis N:StqFastTypeQPlain.no_atomic s k.
Hypothesis P:StqFastTypeQBUnited.pending env s k.
Hypothesis A:retired env s k.
Lemma prior j:(j<=k)%nat -> CsrPathIqLimitReach.separated env s j -> CsrPathRefConserve.safe env s j.
Proof.
 intros J X. pose proof (prefix _ _ _ _ j L J) as U.
 assert (D:StqFastTypeQPlain.no_atomic s j) by (intros a b V;apply N;lia).
 assert (Q:StqFastTypeQBUnited.pending env s j) by (intros a V;apply P;lia).
 exact (CsrPathRefReach.established _ _ _ _ U D Q (CsrPathIqLimitReach.guards _ _ _ _ U D Q X)).
Qed.
Theorem separated:CsrPathIqLimitReach.separated env s k.
Proof.
 intros j. induction j as [j IH] using lt_wf_ind. intros J R. destruct j as [|j];[lia|].
 pose proof (prefix _ _ _ _ (S j) L ltac:(lia)) as U.
 pose proof (prior (S j) ltac:(lia) ltac:(intros x B;apply IH;lia)) as F.
 pose proof (CsrPathSnapRepair.retiring _ _ _ _ U ltac:(intros a b V;apply N;lia)
   ltac:(intros a V;apply P;lia) (CsrPathRefConserve.sufficient _ _ _ _ U F)) as T.
 intros i I E v p a q D W.
 pose proof (A _ J R _ I E _ _ _ D W) as G.
 destruct D as (t&m&h&Alloc&[PS [X [_ [_ Hold]]]]&_&_&_&Addr&_).
 pose proof (proj1 (proj1 Alloc)) as Time.
 assert (V:0<v<128).
 { assert (B:0<=v<128) by exact (bitSlice_bounds 95 102 (word (fst(s(S j))) (Dest.row i))).
   assert (Z:v<>0) by exact (T i I (proj1 (proj1 (andb_true_iff _ _) E))). lia. }
 assert (B:0<=a<128) by (rewrite <- Addr;apply Z.mod_pos_bound;lia).
 destruct (Frame.at_edge _ _ _ _ U) as [d H].
 pose proof (RobCursor.on_trace _ _ _ _ U) as C.
 pose proof (proj1 (RobPort.coordinates _ _ C I)) as B0.
 assert (Z:recorded_tag (fst(s(S j))) (RobPhysical.index (fst(s(S j))) i)<>0).
 { rewrite <- (slot_tag _ _ _ H C I). change (v<>0). lia. }
 refine (CsrPathIqMoveGap.guarded_at _ _ _ _ L N P _ _ V (proj2 J) F q i a p ltac:(lia) B ltac:(lia) W _ G).
 exact (interval _ _ _ _ _ _ _ _ _ _ _ U R B0 Z Alloc (proj2 PS) X
    ltac:(intros x Y;exact (proj1 (Hold _ Y))) W).
Qed.
Theorem reserved j n:(0<j<k)%nat -> ExDivTrace.rst env j=true ->
 StateNextLocal.reserved (fst(s j)) n -> live env s j n -> CsrPathIqPool.separated env s j n.
Proof.
 intros J R [[B0 _] NZ] Y. unfold CsrPathIqPool.separated. cbv zeta. intros t m p h q D S0 E G W. set (v:=recorded_tag (fst(s j)) n) in *. set (a:=address (fst(s p)) h) in *.
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as U.
 pose proof (prior j ltac:(lia) ltac:(intros x B;apply separated;lia)) as F.
 pose proof (proj1 (proj1 D)) as T. pose proof (proj1 S0) as PS.
 assert (B:0<=a<128) by (apply Z.mod_pos_bound;lia).
 assert (V:0<v<128).
 { assert (X:v=StateNextArray.data (fst(s p)) a) by exact (proj2 (proj2 (proj2 (proj2 G)))).
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p U ltac:(lia))) as [d H].
   assert (L0:0<=v<128) by (rewrite X;exact (proj1 (good_tap _ _ H 7 _ ltac:(lia) (proj2 (StateNextArray.fields _ B))))).
   change (v<>0) in NZ. lia. }
 refine (CsrPathIqMoveGap.guarded_at _ _ _ _ L N P _ _ V (proj2 J) F q O a p ltac:(lia) B ltac:(lia) W _ (Y _ _ _ _ _ D S0 E G W)).
 exact (interval _ _ _ _ _ _ _ _ _ _ _ U R B0 NZ D (proj2 PS) (proj1 (proj2 S0))
    ltac:(intros x M;exact (proj1 (proj2 (proj2 (proj2 (proj2 S0))) _ M))) W).
Qed.
End Run.
End CsrPathIqMoveOnly.
