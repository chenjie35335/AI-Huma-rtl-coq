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
From Huma Require Import HumaDutCsrPathIqMoveOnly HumaDutStateNextPushIndex HumaDutStateNextPushRank.
From Huma Require Import HumaDutCsrPathIqOnceGate HumaDutCsrPathIqOnceBirth.
Module CsrPathIqOncePool.
Import CsrPathMarkerOrigin CsrPathFreeClaim WbRobRetained StateNextPoolHistory StateNextWindow
 CsrPathIqOnceGate CsrPathIqOnceBirth.
Definition retired env s k :=
 forall j,(0<j<k)%nat -> ExDivTrace.rst env j=true ->
 forall i,(i<8)%nat -> alloc (fst(s j)) i=true ->
 forall a q,uses env s j i a q -> unspent env s j i a q.
Definition live env s j n :=
 let v:=recorded_tag (fst(s j)) n in
 forall t m p h u, WbRobNonzero.allocated_lane s j n t m ->
 StateNextSource.selected env s m t p -> StateNextInput.elim (fst(s p)) m=false ->
 StateNextFree.grant (fst(s p)) m v h ->
 let a:=address (fst(s p)) h in last env s a v p u ->
 unspent env s j O a u.
Section Run.
Variables (init:State) (env:nat->State) (s:nat->IFF) (k:nat).
Hypothesis L:DutTrace.legal init env s k.
Hypothesis N:StqFastTypeQPlain.no_atomic s k.
Hypothesis P:StqFastTypeQBUnited.pending env s k.
Hypothesis A:retired env s k.
Theorem separated:CsrPathIqLimitReach.separated env s k.
Proof.
 intros j. induction j as [j IH] using lt_wf_ind. intros J R. destruct j as [|j];[lia|].
 pose proof (prefix _ _ _ _ (S j) L ltac:(lia)) as U.
 pose proof (CsrPathIqMoveOnly.prior _ _ _ _ L N P (S j) ltac:(lia) ltac:(intros x B;apply IH;lia)) as F.
 pose proof (CsrPathSnapRepair.retiring _ _ _ _ U ltac:(intros a b V;apply N;lia)
   ltac:(intros a V;apply P;lia) (CsrPathRefConserve.sufficient _ _ _ _ U F)) as T.
 intro i. induction i as [i HI] using lt_wf_ind. intros I E v p a q D W.
 assert (Prev:proved env s (S j) i).
 { intros u l Pos M Y R0 E0. destruct Y as [B0|[-> B0]].
   - exact (IH u B0 ltac:(lia) R0 l M E0).
   - exact (HI l B0 M E0). }
 assert (G:unspent env s (S j) i a q) by (apply (A _ J R i I E);exists p;auto).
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
 pose proof (proj1 W) as Q.
 destruct (start _ _ _ _ _ _ _ (prefix _ _ _ _ q U ltac:(lia)) B W) as [z K].
 refine (intact _ _ _ _ _ L N P (proj2 J) F i q z a v ltac:(lia) ltac:(lia) V B K _ Prev G).
 exact (CsrPathIqMoveOnly.interval _ _ _ _ _ _ _ _ _ _ _ U R B0 Z Alloc (proj2 PS) X
    ltac:(intros x Y;exact (proj1 (Hold _ Y))) W).
Qed.
Theorem reserved j n:(0<j<k)%nat -> ExDivTrace.rst env j=true ->
 StateNextLocal.reserved (fst(s j)) n -> live env s j n -> CsrPathIqPool.separated env s j n.
Proof.
 intros J R [[B0 _] NZ] Y. unfold CsrPathIqPool.separated. cbv zeta. intros t m p h q D S0 E G W. set (v:=recorded_tag (fst(s j)) n) in *. set (a:=address (fst(s p)) h) in *.
 pose proof (prefix _ _ _ _ j L ltac:(lia)) as U.
 pose proof (CsrPathIqMoveOnly.prior _ _ _ _ L N P j ltac:(lia) ltac:(intros x B;apply separated;lia)) as F.
 pose proof (proj1 (proj1 D)) as T. pose proof (proj1 S0) as PS.
 assert (B:0<=a<128) by (apply Z.mod_pos_bound;lia).
 assert (V:0<v<128).
 { assert (X:v=StateNextArray.data (fst(s p)) a) by exact (proj2 (proj2 (proj2 (proj2 G)))).
   destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ p U ltac:(lia))) as [d H].
   assert (L0:0<=v<128) by (rewrite X;exact (proj1 (good_tap _ _ H 7 _ ltac:(lia) (proj2 (StateNextArray.fields _ B))))).
   change (v<>0) in NZ. lia. }
 assert (Prev:proved env s j O).
 { intros u l Pos M C R0 E0. unfold before in C. exact (separated u ltac:(lia) R0 l M E0). }
 pose proof (proj1 W) as Q.
 destruct (start _ _ _ _ _ _ _ (prefix _ _ _ _ q U ltac:(lia)) B W) as [z K].
 refine (intact _ _ _ _ _ L N P (proj2 J) F O q z a v ltac:(lia) ltac:(lia) V B K _ Prev
   (Y _ _ _ _ _ D S0 E G W)).
 exact (CsrPathIqMoveOnly.interval _ _ _ _ _ _ _ _ _ _ _ U R B0 NZ D (proj2 PS) (proj1 (proj2 S0))
    ltac:(intros x M;exact (proj1 (proj2 (proj2 (proj2 (proj2 S0))) _ M))) W).
Qed.
End Run.
End CsrPathIqOncePool.
