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
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge HumaDutEdgeRetire
 HumaDutReadLanes.
Import Bus LoadLogic ReadZero Pack Select.
From Huma Require Import HumaDutCapture HumaDutCapture1 HumaDutDest HumaDutDestTrace HumaDutPrfBank
 HumaDutPrfPort HumaDutPrf HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory LatestVisibleWrite.

From Huma Require Import HumaDutPc HumaDutArb HumaDutPrfWriter.
From Huma Require Import HumaDutMatchDispatch.
From Huma Require Import HumaDutRobFlags HumaDutRobDoneIndex HumaDutPriority.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchLatch HumaDutMatchRename HumaDutMatchPipe
 HumaDutMatchExtract HumaDutMatchTree HumaDutMatchFtqLogic HumaDutStqWrite.
From Huma Require Import HumaDutWbRobMask HumaDutMatchDecode HumaDutTrapLogic HumaDutReadRoute.
Module GprPermitTree.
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
Fixpoint control f q g :=
  match g with
  | Loose l => shape f l 1
  | Off l r => shape f r 1 /\ eqn_at f l 1 (band (RV.lit 1 0) (op r))
  | Compare l c => (0 <=? c) && (c <? 128) && negb (c =? 35) && negb (c =? 99)=true /\
                   eqn_at f l 1 (test q c)
  | Gate l a r => control f q a /\ proper1 f r /\ eqn_at f l 1 (band (op (pin a)) (tap_expr 1 r))
  end.
Inductive vec :=
| Blank (l:link) (c:Z)
| Mask (l:link) (c:Z) (g:gate)
| Union (l:link) (a b:vec).
Definition root v := match v with Blank l _ | Mask l _ _ | Union l _ _=>l end.
Definition spread e :=
 let two:=join 2 1 e e in let four:=join 4 2 two two in let eight:=join 8 4 four four in
 join 22 16 (join 6 4 two four) (join 16 8 eight eight).
Fixpoint tree f q v :=
 match v with
 | Blank l c => eqn_at f l 22 (band (RV.lit 22 c) (RV.lit 22 0))
 | Mask l c g => (negb (Z.testbit c 16) || sealed g)=true /\
     control f q g /\ eqn_at f l 22 (band (RV.lit 22 c) (spread (op (pin g))))
 | Union l a b => tree f q a /\ tree f q b /\ eqn_at f l 22 (VExprBinOp VBinBOr (op (root a)) (op (root b)))
 end.
Record lane := Lane { queue:link; permit:link; valid:link; middle:link; nonzero:link; bits:vec }.
Definition checked f x :=
  shape f (queue x) 43 /\ shape f (valid x) 1 /\ shape f (nonzero x) 1 /\
  tree f (queue x) (bits x) /\
  eqn_at f (middle x) 1 (band (tap_expr 1 (t (root (bits x)) 22 16)) (op (nonzero x))) /\
  eqn_at f (permit x) 1 (band (op (middle x)) (op (valid x))).
Lemma restore ps x : checked (cache ps) x -> checked (row_at cells) x.
Proof.
  assert (E:forall q g, control (cache ps) q g -> control (row_at cells) q g).
  { intros q g. induction g;cbn [control];unfold proper1,shape,eqn_at;rewrite !cache_ok;tauto. }
  assert (T:forall q v, tree (cache ps) q v -> tree (row_at cells) q v).
  { intros q v. induction v;cbn [tree];unfold eqn_at;rewrite !cache_ok;[auto|intros [A [B C]];exact (conj A (conj (E _ _ B) C))|tauto]. }
  unfold checked,shape,eqn_at. rewrite !cache_ok.
  intros (A & B & C & D & F & G). exact (conj A (conj B (conj C (conj (T _ _ D) (conj F G))))).
Qed.
End GprPermitTree.
