From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge
 HumaDutEdgeRetire HumaDutReadLanes HumaDutRobDoneBase HumaDutTrapAgreement.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutStateNextPlan HumaDutStateNextBase HumaDutStateNextStep
 HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank HumaDutPrfPort
 HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.
From Huma Require Import HumaDutStateNextCondition HumaDutStateNextHistory.
From Huma Require Import HumaDutStateNextTag HumaDutStateNextBundlePins HumaDutStateNextBundle HumaDutPc
 HumaDutStateNextRefine HumaDutStateNextOverwrite HumaDutStateNextCollision
 HumaDutArb HumaDutArbWriter HumaDutArbHistory HumaDutArbResults HumaDutArbReplay HumaDutPrfWriter.
From Huma Require Import HumaDutStateNextTimeline HumaDutStateNextVisible
 HumaDutWbRobSource HumaDutWbRobLatest HumaDutWbRobOwner HumaDutWbRobOrigin HumaDutWbRobRetained
 HumaDutRobDonePhysical HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDispatch.
From Huma Require Import HumaDutStateNextOwner HumaDutStateNextProducer HumaDutWbRobEdge
  HumaDutWbRobAlloc HumaDutWbRobTagTrace HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutStateNextLocal HumaDutStateNextAge HumaDutStateNextInvariant
 HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite
 HumaDutWbRobEnqueue HumaDutWbRobOwned HumaDutWbRobDispatch HumaDutWbRobGeneration
 HumaDutWbRobHistory HumaDutWbRobOrdinary HumaDutRobDoneEnqueue HumaDutRobDoneRetention
 HumaDutRobDoneAllocation HumaDutRobDoneSurvivor HumaDutRobDoneHistory.
From Huma Require Import HumaDutWbRobMask HumaDutGprOrigin HumaDutGprOriginCert
 HumaDutGprOriginMatch HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitTree.
From Huma Require Import HumaDutMatchPipeEdge HumaDutMatchReplay HumaDutGprPermitEval
 HumaDutMatchPath HumaDutMatchMux HumaDutGprCommit HumaDutWb.
From Huma Require Import HumaDutGprPermitFlow HumaDutGprPermitPins HumaDutGprPermit
 HumaDutMatchRoutes HumaDutGprOriginLink HumaDutReclaim HumaDutArbKill HumaDutCsrIrq.
Import GprPermitTree GprPermitFast GprPermitEval.
From Huma Require Import HumaDutGprPositiveMask.
From Huma Require Import HumaDutGprPositivePins.
From Huma Require Import HumaDutGprPositiveBit.
From Huma Require Import HumaDutGprPositiveOp.
From Huma Require Import HumaDutGprPositiveFields.
From Huma Require Import HumaDutGprPositiveFlow HumaDutStqFastTypeFault.
From Huma Require Import HumaDutGprPositiveReplay HumaDutGprAddr HumaDutRdPlan HumaDutRdLookup
 HumaDutRdDecode HumaDutNoWrite HumaDutUpper HumaDutResultRd HumaDutLoadDecode HumaDutUValue.
From Huma Require Import HumaDutGprPositiveLookup HumaDutGprOriginCommit HumaDutFetchLine
 HumaDutExLoadReplay HumaDutChecker HumaDutCapture0.
From Huma Require Import HumaDutGprPositiveAddress HumaDutStqFastTypePf HumaDutCsrEvent HumaDutGprSplit
 HumaDutGprData HumaDutGprTrace HumaDutRobMask.
From Huma Require Import HumaDutGprPositive HumaDutStqFastTypeRetire HumaDutLdEnable
 HumaDutLdStep HumaDutRdStep HumaDutExDivRoute HumaDutWbRobExplain HumaDutWbRobExecution
 HumaDutWbRobTransition HumaDutWbRobLoadFire HumaDutWbRobFall HumaDutWbRobNonzero
 HumaDutWbRobExclusive HumaDutWbRobPacket HumaDutWbRobCommit HumaDutWbRob
 HumaDutArbIssue HumaDutArbExec HumaDutArbInteger HumaDutArbProducer HumaDutArbKill.
From Huma Require Import HumaDutArbGate HumaDutExMulMask.
Module GprIqMask.
Import MatchTree MatchExtract.
Definition fill165 e :=
 let m:=Arb.fill e in let q:=Arb.double 2 (Arb.double 1 e) in
 join 165 128 (join 37 32 (join 5 4 e q) m) (Arb.double 64 (Arb.double 32 m)).
Record hop:=Hop {term:link; merged:link}.
Definition packet := nat->MatchTree.tree.
Definition gates := nat->tap.
Definition top xs := match xs with []=>L 0 0 0|h::_=>merged h end.
Fixpoint check f (src:packet) (g:gates) xs:bool :=
 match xs with
 | []=>true
 | h::tl=> let i:=List.length tl in
    check f src g tl &&
    GprPermitFast.proper_b f (g i) &&
    GprPermitFast.drives_b f (term h) 165
      (VExprBinOp VBinBAnd (expr (src i)) (fill165 (tap_expr 1 (g i)))) &&
    match tl with
    | []=>id (term h)=?id (merged h)
    | _=> GprPermitFast.drives_b f (merged h) 165
         (VExprBinOp VBinBOr (op (top tl)) (op (term h)))
    end
 end.
Definition owner st (g:gates) bound j :=
 (j<bound)%nat /\ forall i, (i<bound)%nat -> pick st 1 (g i)=Z.b2z (Nat.eqb j i).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (Select.good d st 165).
Lemma expand : ExMulMask.expand d st 165 fill165.
Proof.
 intros e b T.
 pose proof (ArbGate.expand d st e b T) as V.
 pose proof (Pack.evaluate_join d st 32 _ _ _ _ ltac:(lia) V V) as P.
 pose proof (Pack.evaluate_join d st 64 _ _ _ _ ltac:(lia) P P) as Q.
 pose proof (Pack.evaluate_join d st 1 _ _ _ _ ltac:(lia) T T) as A.
 pose proof (Pack.evaluate_join d st 2 _ _ _ _ ltac:(lia) A A) as B.
 pose proof (join_value d st 1 4 _ _ _ _ ltac:(lia) ltac:(lia) T B) as C.
 pose proof (join_value d st 5 32 _ _ _ _ ltac:(lia) ltac:(lia) C V) as R.
 pose proof (join_value d st 37 128 _ _ _ _ ltac:(lia) ltac:(lia) R Q) as S.
 destruct b;exact S.
Qed.
Variable ps:list nat.
Local Notation cache := (WbRobMask.cache ps).
Lemma leaf t l r b :
 well t -> width_of_tree t=165 -> GprPermitFast.proper_b cache r=true ->
 GprPermitFast.drives_b cache l 165 (VExprBinOp VBinBAnd (expr t) (fill165 (tap_expr 1 r)))=true ->
 pick st 1 r=Z.b2z b ->
 G (op l) (if b then contents st t else 0).
Proof.
 intros W K B D V. apply GprPermitFast.proper_ok in B.
 unfold GprPermitTree.proper1,WbRobMask.shape in B. rewrite WbRobMask.cache_ok in B.
 pose proof (proj2 (good_tap d st H 1 r ltac:(lia) B)) as A. rewrite V in A.
 pose proof (expand _ _ A) as M.
 pose proof (evaluate _ _ _ H W) as X.
 rewrite K in X. destruct X as [U E].
 assert (R:0<=(if b then contents st t else 0)<2^165) by (destruct b;lia).
 split;[exact R|]. apply (Frame.compute _ _ H _ _ _ _ _ _ (GprPositiveMask.extract _ _ _ _ D)).
 apply Pack.resize_same;[lia|exact R|].
 unfold ev. cbn [evalExpr]. fold (ev d st). rewrite E,M.
 change (Sret (HMapBits (szBAnd (Build_SZ (contents st t) 165 false)
    (Build_SZ (if b then 2^165-1 else 0) 165 false))) =
    value 165 (if b then contents st t else 0)).
 destruct b.
 - rewrite (Pack.mask 165 _ ltac:(lia) U). reflexivity.
 - unfold szBAnd,szNorm,szNormZ. cbn [zof szof snof].
   rewrite !Z.mod_0_l,Z.land_0_r by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
Lemma merge_right l a b x : drives l 165 (VExprBinOp VBinBOr (op a) (op b)) ->
 G (op a) 0 -> G (op b) x -> G (op l) x.
Proof.
 intros T [_ P] [X Q]. split;[exact X|].
 apply (Frame.compute _ _ H _ _ _ _ _ _ T). apply Pack.resize_same;[lia|exact X|].
 unfold ev. cbn [evalExpr]. fold (ev d st). rewrite P,Q.
 change (Sret (HMapBits (szBOr (Build_SZ 0 165 false) (Build_SZ x 165 false))) = value 165 x).
 unfold szBOr,szNorm,szNormZ. cbn [zof szof snof].
 rewrite Z.max_id,!Z.mod_0_l,Z.lor_0_l,!Z.mod_mod,(Z.mod_small _ _ X) by (apply Z.pow_nonzero;lia). reflexivity.
Qed.
Variables (src:packet) (g:gates).
Lemma chain j xs :
 check cache src g xs=true -> xs<>[] ->
 (forall i, (i<List.length xs)%nat -> well (src i) /\ width_of_tree (src i)=165) ->
 (forall i, (i<List.length xs)%nat -> pick st 1 (g i)=Z.b2z (Nat.eqb j i)) ->
 G (op (top xs)) (if Nat.ltb j (List.length xs) then contents st (src j) else 0).
Proof.
 induction xs as [|h tl IH];intros V N W M;[contradiction|].
 cbn [check] in V. rewrite !andb_true_iff in V. destruct V as [[[A B] C] E].
 cbn [List.length] in W,M |- *. cbn [top].
 destruct (W _ (Nat.lt_succ_diag_r _)) as [T U].
 pose proof (leaf _ _ _ _ T U B C (M _ (Nat.lt_succ_diag_r _))) as X.
 assert (Bound:tl=[] \/ tl<>[]) by (destruct tl;[auto|right;discriminate]). destruct Bound as [Z|Z].
 - subst tl. apply Z.eqb_eq in E. unfold op in *. rewrite <- E.
   change (List.length (@nil hop)) with O in X |- *.
   replace (Nat.ltb j 1) with (Nat.eqb j 0) by (destruct j;reflexivity).
   destruct (Nat.eqb j 0) eqn:F;[apply Nat.eqb_eq in F;subst j|];exact X.
 - pose proof (IH A Z (fun i I=>W i ltac:(lia)) (fun i I=>M i ltac:(lia))) as Y.
   assert (D:drives (merged h) 165 (VExprBinOp VBinBOr (op (top tl)) (op (term h)))).
   { apply (GprPositiveMask.extract ps). destruct tl;[contradiction|exact E]. }
   destruct (Nat.eqb j (List.length tl)) eqn:F.
   + apply Nat.eqb_eq in F. subst j. rewrite Nat.ltb_irrefl in Y.
     rewrite (proj2 (Nat.ltb_lt _ _) (Nat.lt_succ_diag_r _)).
     exact (merge_right _ _ _ _ D Y X).
   + apply Nat.eqb_neq in F.
     replace (Nat.ltb j (S (List.length tl))) with (Nat.ltb j (List.length tl))
       by (apply Bool.eq_iff_eq_true;rewrite !Nat.ltb_lt;lia).
     exact (ExMulMask.merge d st H 165 _ _ _ _ ltac:(lia) D Y X).
Qed.
Lemma selected j xs n :
 check cache src g xs=true -> List.length xs=n ->
 (forall i, (i<n)%nat -> well (src i) /\ width_of_tree (src i)=165) ->
 owner st g n j -> word st (id (top xs))=contents st (src j).
Proof.
 intros V <- W [I X]. pose proof (chain j xs V ltac:(intro E;rewrite E in I;inversion I) W X) as D.
 rewrite (proj2 (Nat.ltb_lt _ _) I) in D. exact (MatchFtqBus.same _ _ _ _ _ D).
Qed.
End Circuit.
End GprIqMask.
