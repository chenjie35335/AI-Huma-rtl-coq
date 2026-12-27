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
From Huma Require Import HumaDutGprOriginCommit HumaDutSqNextReplay HumaDutSqNextDispatch
 HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutMatchPipeEdge HumaDutMatchRoutes HumaDutMatchPath
 HumaDutMatchMux HumaDutMatchReplay HumaDutWbRobRest HumaDutWbRobCapture HumaDutStq
 HumaDutStqProtocol HumaDutLoadHistory.
From Huma Require Import HumaDutSqNextControl HumaDutSqNextPermit HumaDutMemReadyPermit
 HumaDutReclaim HumaDutCsrIrq HumaDutSqNextPins HumaDutLoadAddress HumaDutArbBus HumaDutStqTrace
 HumaDutReadRoute.
From Huma Require Import HumaDutGprPermitPins HumaDutExLoadBits.
Import WbRobMask GprPermitFast.
From Huma Require Import HumaDutStqFastTypeAmoBus.
Module StqFastTypeAmoTree.
Module B165:=StqFastTypeAmoBus.
Definition proper_n f n (p:tap) :=
 shape_b f (ReadZero.L (key p) (Bus.page p) (Bus.index p)) (size p) &&
 match offset p with None=>size p=?n | Some o=>(0<=?o)&&(o+n<=?size p)&&(size p<?2^32) end.
Fixpoint good_bus f b :=
 match b with
 | B165.Four=>true | B165.Zero n=>0<?n
 | B165.Wire n p=>(0<?n)&&proper_n f n p
 | B165.Cat l r=>good_bus f l && good_bus f r && (0<?B165.width l) &&
    (0<?B165.width r) && (B165.width r<?2^32)
 end.
Lemma tap_ok ps n p : proper_n (cache ps) n p=true -> proper n p.
Proof.
 unfold proper_n,proper. rewrite andb_true_iff. intros [A B].
 apply shape_ok in A. unfold shape in A. rewrite cache_ok in A. split;[exact A|].
 destruct (offset p);[rewrite !andb_true_iff,!Z.leb_le,Z.ltb_lt in B;tauto|now apply Z.eqb_eq].
Qed.
Lemma bus_ok ps b : good_bus (cache ps) b=true -> B165.valid b.
Proof.
 induction b;cbn [good_bus B165.valid].
 - apply Z.ltb_lt.
 - auto.
 - rewrite andb_true_iff,Z.ltb_lt. intros [A B]. exact (conj A (tap_ok _ _ _ B)).
 - rewrite !andb_true_iff,!Z.ltb_lt;tauto.
Qed.
Lemma drive_ok ps l w e : drives_b (cache ps) l w e=true -> drives l w e.
Proof. intro D. apply drives_ok in D. unfold eqn_at in D. rewrite cache_ok in D. exact D. Qed.
Lemma size_ok ps l w : shape_b (cache ps) l w=true -> atwidth l w.
Proof. intro D. apply shape_ok in D. unfold shape in D. rewrite cache_ok in D. exact D. Qed.
Definition spread w (e:RV.expr) :=
 let a:=join 2 1 e e in let b:=join 4 2 a a in let c:=join 8 4 b b in
 let x:=join 16 8 c c in let y:=join 32 16 x x in let z:=join 64 32 y y in
 let h:=if w=?165 then join 37 32 (join 5 4 e b) y else join 40 32 c y in
 join w 128 h (join 128 64 z z).
Definition masked w b g:=VExprBinOp VBinBAnd (B165.expr b) (spread w (tap_expr 1 g)).
Inductive tree := Mask (l:link) (i:nat) (g:tap) | Merge (l:link) (a b:tree).
Definition root v := match v with Mask l _ _|Merge l _ _=>l end.
Definition edge a b := VExprBinOp VBinBOr (op (root a)) (op (root b)).
Fixpoint verify f w (feed:nat->B165.bus) (bound:nat) v :=
 match v with
 | Mask l i g => (Z.of_nat i <? Z.of_nat bound) && proper_n f 1 g &&
   drives_b f l w (masked w (feed i) g)
 | Merge l a b => verify f w feed bound a && verify f w feed bound b && drives_b f l w (edge a b)
 end.
Fixpoint route st v k :=
 match v with
 | Mask _ i g=>i=k /\ pick st 1 g=1
 | Merge _ a b=>route st a k \/ route st b k
 end.
Definition hit st v n := Z.testbit (word st (id (root v))) n=true.
Definition data st b n := Z.testbit (B165.val st b) n=true.
Section Logic.
Variables d st:State.
Hypothesis H:observed d st.
Lemma distribution w g :
 (w=165 \/ w=168) -> proper 1 g ->
 ExLoadBits.models d st w (spread w (tap_expr 1 g)) (fun _=>pick st 1 g=?1).
Proof.
 intros W G. pose proof (RobFlags.bit_at d st H _ G) as X.
 exists (if pick st 1 g=?1 then Z.ones w else 0). split.
 - generalize X. generalize (tap_expr 1 g). clear X. intros e X.
   destruct W as [->| ->];unfold ev,spread,join,RV.cast in *;cbn [Z.eqb Pos.eqb evalExpr sfbits];rewrite X;destruct (pick st 1 g=?1);reflexivity.
 - intros i I. destruct (_=?1);[apply Z.ones_spec_low;lia|apply Z.bits_0].
Qed.
Lemma recover ps w feed bound n v :
 (w=165 \/ w=168) -> 0<=n<w ->
 (forall i, (i<bound)%nat -> B165.valid (feed i) /\ B165.width (feed i)=w) ->
 verify (cache ps) w feed bound v=true ->
 atwidth (root v) w /\
 (hit st v n -> exists k, (k<bound)%nat /\ route st v k /\ data st (feed k) n).
Proof.
 intros W N V. induction v as [l i g|l a A b B];cbn [verify root route].
 - rewrite !andb_true_iff,Z.ltb_lt. intros [[I G] D].
   apply drive_ok in D. split;[exact (width_of _ _ _ D)|].
   assert (K:(i<bound)%nat) by lia. destruct (V i K) as [X Y].
   pose proof (B165.evaluate _ _ _ H X) as E. rewrite Y in E.
   pose proof (ExLoadBits.conjunction d st w _ _ _ _ (ExLoadBits.from_good d st _ _ _ E)
     (distribution w g W (tap_ok _ _ _ G))) as F.
   pose proof (ExLoadBits.drive d st H l w _ _ ltac:(lia) D F n N) as T.
   unfold hit. cbn [root]. unfold ExLoadBits.test in T. rewrite T,andb_true_iff,Z.eqb_eq.
   intros [P R]. exists i. exact (conj K (conj (conj eq_refl R) P)).
 - rewrite !andb_true_iff. intros [[I J] D]. apply drive_ok in D.
   split;[exact (width_of _ _ _ D)|]. destruct (A I) as [P U]. destruct (B J) as [Q T].
   pose proof (ExLoadBits.disjunction d st w (op (root a)) (op (root b)) _ _
     (ExLoadBits.from_good d st w (op (root a)) _ (PhysicalPc.get _ _ H _ _ _ _ P))
     (ExLoadBits.from_good d st w (op (root b)) _ (PhysicalPc.get _ _ H _ _ _ _ Q))) as F.
   pose proof (ExLoadBits.drive d st H l w _ _ ltac:(lia) D F n N) as R.
   unfold hit. cbn [root]. unfold ExLoadBits.test in R. rewrite R,orb_true_iff.
   intros [L|L];[destruct (U L) as [i [K [S O]]]|destruct (T L) as [i [K [S O]]]];
    exists i;auto.
Qed.
End Logic.
End StqFastTypeAmoTree.
