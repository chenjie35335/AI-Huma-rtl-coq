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
Module StqFastTypeAmoBus.
Inductive bus :=
| Zero (n:Z) | Four
| Wire (n:Z) (t:tap)
| Cat (l r:bus).
Fixpoint width b :=
  match b with Zero n | Wire n _ => n | Four=>5 | Cat l r => width l + width r end.
Fixpoint expr b :=
  match b with Zero n => RV.lit n 0 | Four=>RV.lit 5 4 | Wire n t => tap_expr n t
  | Cat l r => join (width l + width r) (width r) (expr l) (expr r) end.
Fixpoint val st b :=
  match b with Zero _ => 0 | Four=>4 | Wire n t => pick st n t
  | Cat l r => parts (val st l) (val st r) (width l) (width r) end.
Fixpoint valid b :=
  match b with Zero n => 0<n | Four=>True | Wire n t => 0<n /\ proper n t
  | Cat l r => valid l /\ valid r /\ 0<width l /\ 0<width r<2^32 end.
Lemma evaluate d st b : observed d st -> valid b -> Select.good d st (width b) (expr b) (val st b).
Proof.
  intros H. induction b as [n| |n t|l X r Y];cbn [valid width expr val].
  - intros N. split;[split;[lia|apply Z.pow_pos_nonneg;lia]|reflexivity].
  - intro. split;[lia|reflexivity].
  - intros [N T]. exact (good_tap _ _ H _ _ N T).
  - intros (L & R & W & N). split;[apply ArbBus.range;lia|].
    exact (join_value _ _ _ _ _ _ _ _ W N (proj2 (X L)) (proj2 (Y R))).
Qed.
Fixpoint field b i n :=
  match b with
  | Four=>None | Zero m => if i+n <=? m then Some None else None
  | Wire m t => if (i =? 0) && (n =? m) then Some (Some t) else None
  | Cat l r => if i+n <=? width r then field r i n else
    if width r <=? i then field l (i-width r) n else None
  end.
Definition read st n (t:option tap) := match t with Some x => pick st n x | None => 0 end.
Lemma slice d st b i n t :
  observed d st -> valid b -> 0<=i -> 0<n -> i+n<=width b -> field b i n = Some t ->
  StqWrite.cut (val st b) i n = read st n t.
Proof.
  intros H. revert i. induction b as [m| |m x|l X r Y];intros i V I N W F;
    cbn [val width field valid] in *.
  - destruct (_ <=? _) in F;[|discriminate]. injection F as <-.
    unfold StqWrite.cut. rewrite bitSlice_alt by lia. unfold bitSlice'.
    rewrite Z.div_0_l,Z.mod_0_l by (apply Z.pow_nonzero;lia). reflexivity.
  - discriminate.
  - destruct ((_ =? _) && _) eqn:T;[|discriminate]. injection F as <-.
    apply andb_true_iff in T as [D E]. apply Z.eqb_eq in D,E. subst i m.
    rewrite StqWrite.cut_zero by lia. apply Z.mod_small. exact (proj1 (good_tap _ _ H _ _ N (proj2 V))).
  - destruct V as (L & R & A & B).
    destruct (i+n <=? width r) eqn:G.
    + apply Z.leb_le in G. rewrite StqWrite.cut_split by lia.
      rewrite (proj2 (Z.ltb_lt i (width r)) ltac:(lia)). exact (Y _ R I N G F).
    + destruct (width r <=? i) eqn:T;[|discriminate]. apply Z.leb_le in T.
      rewrite StqWrite.cut_split by lia. rewrite (proj2 (Z.ltb_ge _ _) T). apply X;auto;lia.
Qed.
End StqFastTypeAmoBus.
