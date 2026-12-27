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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert HumaDutSqNextAlloc.
Import SqNextCert SqNextAlloc.
From Huma Require Import HumaDutSqNextValid HumaDutSqNextFields HumaDutRetire.
Import SqNextValid.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutMemStep HumaDutStqDataHistory HumaDutStqDataBridge.
From Huma Require Import HumaDutStqDataMem HumaDutSqNextPermit.
From Huma Require Import HumaDutSqNextMem HumaDutStqDataIssue HumaDutStqDataExecute.
From Huma Require Import HumaDutStqDataFinal.
From Huma Require Import HumaDutSqNextUpdate HumaDutSqNextDispatch HumaDutPriority HumaDutRobDonePhysical.
Import SqNextUpdate SqNextDispatch.
From Huma Require Import HumaDutSqNextReplay HumaDutSqNextWaveCert HumaDutSqNextWaves
 HumaDutSqNextMonitors HumaDutSqNextSignals HumaDutSqNextCollision.
From Huma Require Import HumaDutSqNextGeneration.
Import SqNextGeneration SqNextSignals.
From Huma Require Import HumaDutExLoadMux HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutExLoadObserver HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadResponse
 HumaDutExLoadFinal HumaDutReadZero HumaDutPc.
Import SqNextSensors SqNextSignals.
From Huma Require Import HumaDutLdOwnerRead.
Import LdOwnerRead.
From Huma Require Import HumaDutLdOwnerPins.
Import LdOwnerPins.
From Huma Require Import HumaDutLdOwnerUpdate HumaDutSqNextOwnership.
Import LdOwnerUpdate.
From Huma Require Import HumaDutLdOwnerHistory.
Module ExLoadAgCheck.
(* Equality for the small RTLIL fragment used in the LDQ. Unsupported
   syntax always fails so a successful check entails full AST equality. *)
Definition opb (x y:VBinOp) : bool :=
 match x,y with
 | VBinBAnd,VBinBAnd | VBinBOr,VBinBOr | VBinShl,VBinShl
 | VBinEq,VBinEq | VBinLAnd,VBinLAnd => true
 | _,_ => false end.
Lemma op_ok x y : opb x y = true -> x=y.
Proof. destruct x;try discriminate;destruct y;try discriminate;reflexivity. Qed.
Fixpoint same (x y:RV.expr) : bool :=
 match x,y with
 | VExprPriLiteral (VPriLiteralNumber (VNumberIntegral (VIntegralHex (Some n) v))),
   VExprPriLiteral (VPriLiteralNumber (VNumberIntegral (VIntegralHex (Some m) u))) =>
     (n =? m) && (v =? u)
 | VExprId a,VExprId b => a =? b
 | VExprPriSelectConstRange a b c,VExprPriSelectConstRange u v w
 | VExprCond a b c,VExprCond u v w => same a u && same b v && same c w
 | VExprCast a b,VExprCast u v => same a u && same b v
 | VExprUniOp VUniOr a,VExprUniOp VUniOr b => same a b
 | VExprBinOp op a b,VExprBinOp op' u v => opb op op' && same a u && same b v
 | _,_ => false end.
Lemma same_ok x y : same x y = true -> x=y.
Proof.
 revert x y. fix IH 1. intros x y. destruct x;cbn [same];try discriminate;
 destruct y;try discriminate;intro H.
 all: repeat match type of H with context[match ?a with _ => _ end] => destruct a; try discriminate end.
 all: repeat rewrite andb_true_iff in H;repeat rewrite Z.eqb_eq in H;
   repeat match goal with K:_ /\ _ |- _ => destruct K end;
   f_equal;try first [assumption|apply op_ok;assumption|apply IH;assumption]. now subst.
Qed.
Definition widthb f p n :=
 match f (pg p) (ix p) with
 | Some (RV.Eqn j u _ None _) => (j =? id p) && (u =? n)
 | _ => false end.
Lemma member_ok f p n : widthb f p n = true -> member f p n.
Proof.
 unfold widthb,member. destruct (f _ _) as [[j u _ [a|] _]|];try discriminate.
 now rewrite andb_true_iff,!Z.eqb_eq.
Qed.
Definition lineb f p n b x :=
 match f (pg p) (ix p) with
 | Some (RV.Eqn j u c None y) =>
     (j =? id p) && (u =? n) && Bool.eqb c b && same y (RV.resize n x)
 | _ => false end.
Lemma line_ok f p n b x : lineb f p n b x = true ->
 f (pg p) (ix p) = Some (RV.Eqn (id p) n b None (RV.resize n x)).
Proof.
 unfold lineb. destruct (f _ _) as [[j u c [a|] y]|];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq,Bool.eqb_true_iff. intros [[[-> ->] ->] Y].
 now rewrite (same_ok _ _ Y).
Qed.
Definition routeb f p n x := lineb f p n false x.
Lemma route_ok f p n x : routeb f p n x = true -> route_eq f p n x.
Proof. apply line_ok. Qed.
End ExLoadAgCheck.
