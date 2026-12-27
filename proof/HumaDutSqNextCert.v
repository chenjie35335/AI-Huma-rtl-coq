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
From Huma Require Import HumaDutSqNextMetadata.
Import SqNextRoutes.
Module SqNextCert.
Definition eql (x y:VPriLiteral) : {x=y}+{x<>y}.
Proof. repeat decide equality. Defined.
Definition eqop (x y:VBinOp) : {x=y}+{x<>y}.
Proof. decide equality. Defined.
Fixpoint same (x y:RV.expr) : bool := match x,y with
 | VExprPriLiteral l,VExprPriLiteral r => if eql l r then true else false
 | VExprId i,VExprId j => i =? j
 | VExprPriSelectConstRange a b c,VExprPriSelectConstRange p q r =>
   same a p && same b q && same c r
 | VExprCast a b,VExprCast p q => same a p && same b q
 | VExprBinOp op a b,VExprBinOp op' p q =>
   if eqop op op' then same a p && same b q else false
 | _,_ => false end.
Lemma sound x y : same x y = true -> x=y.
Proof.
 revert y. induction x;cbn [same]; try discriminate;
 destruct y; try discriminate; cbn [same];
 repeat match goal with
 | |- context[if ?e then _ else _] => destruct e;[subst|discriminate]
 end; rewrite ?andb_true_iff,?Z.eqb_eq;intros;f_equal;intuition.
Qed.
Definition test f p e :=
 match f (pg p) (ix p) with
 | Some (RV.Eqn k w false None x) => (k =? id p) && (w =? 147) && same x (RV.resize 147 e)
 | _ => false end.
Lemma test_ok p e : test cache p e = true -> drives p 147 e.
Proof.
 unfold drives,test. rewrite cached.
 destruct (row_at cells (pg p) (ix p)) as [[k w c a x]|];[|discriminate].
 destruct c,a;try discriminate. rewrite !andb_true_iff,!Z.eqb_eq.
 intros [[-> ->] T]. rewrite (sound _ _ T). reflexivity.
Qed.
Fixpoint audit f ps data sel n :=
 test f (masked ps n) (VExprBinOp VBinBAnd (data n) (stretch (sel n))) &&
 match n with
 | O => true
 | S m => test f (rowpin ps n)
    (VExprBinOp VBinBOr (ref (rowpin ps m)) (ref (masked ps n))) && audit f ps data sel m end.
Lemma audited ps data sel n : audit cache ps data sel n = true ->
 chain (row_at cells) ps data sel n.
Proof.
 induction n;cbn [audit chain];rewrite !andb_true_iff;intuition (apply test_ok;assumption).
Qed.
Definition inspect f i := audit f (wires i) (raw i) (rowtap i) 15 &&
 audit f (mux i) data (coltap i) 7 && (id (rowpin (mux i) 7) =? Dest.row i).
Lemma checked : forallb (inspect cache) (seq 0 8) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma valid i : (i<8)%nat -> spec (row_at cells) i.
Proof.
 intro I. pose proof checked as T. rewrite forallb_forall in T.
 specialize (T i ltac:(apply in_seq;lia)). unfold inspect in T.
 rewrite !andb_true_iff,Z.eqb_eq in T. destruct T as [[A B] E].
 exact (conj (audited _ _ _ _ A) (conj (audited _ _ _ _ B) E)).
Qed.
End SqNextCert.
