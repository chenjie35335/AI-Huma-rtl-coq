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
Module StqFastTypeTree.
Import WbRobMask.
Definition full l := Tap (id l) 1 None (ReadZero.page l) (idx l).
Inductive gate :=
| Loose (l:link)
| Off (l r:link)
| Compare (l:link) (code:Z)
| Gate (l:link) (a:gate) (r:tap).
Definition pin g := match g with Loose l | Off l _ | Compare l _ | Gate l _ _ => l end.
Fixpoint sealed g := match g with Loose _=>false | Gate _ a _=>sealed a | _=>true end.
Definition band (a b:RV.expr) := VExprBinOp VBinBAnd a b.
Definition test q c := VExprBinOp VBinEq (tap_expr 7 (t q 43 11)) (RV.lit 7 c).
Definition proper1 (f:lookup_fn) r :=
  shape f (L (key r) (Bus.page r) (Bus.index r)) (size r) /\
  match offset r with None=>size r=1|Some o=>0<=o /\ o+1<=size r /\ size r<2^32 end.
Definition special c := ((c =? 3) || (c =? 35) || (c =? 99))%bool.
Definition primary g := match g with Compare _ c => special c | _ => false end.
Definition eligible g c := match g with Compare _ n => c =? n | _ => false end.
Fixpoint control f q g :=
  match g with
  | Loose l => shape f l 1
  | Off l r => shape f r 1 /\ eqn_at f l 1 (band (RV.lit 1 0) (op r))
  | Compare l c => (0 <=? c) && (c <? 128) =true /\
                   eqn_at f l 1 (test q c)
  | Gate l a r => primary a=false /\ control f q a /\ proper1 f r /\ eqn_at f l 1 (band (op (pin a)) (tap_expr 1 r))
  end.
Inductive vec :=
| Blank (l:link) (c:Z)
| Mask (l:link) (c:Z) (g:gate)
| Union (l:link) (a b:vec).
Definition root v := match v with Blank l _ | Mask l _ _ | Union l _ _=>l end.
Definition spread e :=
 let two:=join 2 1 e e in let four:=join 4 2 two two in let eight:=join 8 4 four four in
 join 22 16 (join 6 4 two four) (join 16 8 eight eight).
Definition upper z := Z.shiftr z 17.
Definition neutral k := negb (Z.testbit k 2) || Z.testbit k 3 || Z.testbit k 4 ||
   (Z.testbit k 0 && Z.testbit k 1).
Fixpoint expect v code :=
 match v with
 | Blank _ _ => 0
 | Mask _ c g => if eligible g code then upper (c mod 2^22) else 0
 | Union _ a b => Z.lor (expect a code) (expect b code)
 end.
Fixpoint tree f q v :=
 match v with
 | Blank l c => eqn_at f l 22 (band (RV.lit 22 c) (RV.lit 22 0))
 | Mask l c g => let h:=upper (c mod 2^22) in
     ((h=?0) || sealed g)=true /\ (neutral h || primary g)=true /\
     control f q g /\ eqn_at f l 22 (band (RV.lit 22 c) (spread (op (pin g))))
 | Union l a b => tree f q a /\ tree f q b /\ eqn_at f l 22 (VExprBinOp VBinBOr (op (root a)) (op (root b)))
 end.
Definition repeat5 e := let two:=join 2 1 e e in join 5 4 e (join 4 2 two two).
Record lane := Lane { queue:link; raw:link; valid:link; bits:vec }.
Definition checked f x :=
  shape f (queue x) 43 /\
  tree f (queue x) (bits x) /\
  eqn_at f (valid x) 1 (VExprUniOp VUniNeg (RV.resize 1 (tap_expr 1 (t (queue x) 43 10)))) /\
  eqn_at f (raw x) 5 (band (tap_expr 5 (t (root (bits x)) 22 17)) (repeat5 (op (valid x)))) /\
  expect (bits x) 3=5 /\ expect (bits x) 35=6 /\ expect (bits x) 99=4.
Lemma restore ps x : checked (cache ps) x -> checked (row_at cells) x.
Proof.
  assert (E:forall q g, control (cache ps) q g -> control (row_at cells) q g).
  { intros q g. induction g;cbn [control];unfold proper1,shape,eqn_at;rewrite !cache_ok;tauto. }
  assert (T:forall q v, tree (cache ps) q v -> tree (row_at cells) q v).
  { intros q v. induction v;cbn [tree];unfold eqn_at;rewrite !cache_ok;
    [auto|intros (A & B & C & D);exact (conj A (conj B (conj (E _ _ C) D)))|tauto]. }
  unfold checked,shape,eqn_at. rewrite !cache_ok.
  intros (A & B & C). exact (conj A (conj (T _ _ B) C)).
Qed.
End StqFastTypeTree.
