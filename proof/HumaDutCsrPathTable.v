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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
From Huma Require Import HumaDutRdDecode HumaDutRdPlan HumaDutRdLookup HumaDutRdStep.
From Huma Require Import HumaDutUpper HumaDutUChain.
Import Upper.
From Huma Require Import HumaDutUData HumaDutSeqDecode HumaDutStatusBits.
From Huma Require Import HumaDutNpcNextField.
Import NpcNextField.
From Huma Require Import HumaDutUMux.
From Huma Require Import HumaDutNpcNextIndirect HumaDutUValue.
From Huma Require Import HumaDutBankRef HumaDutCsrNormalImmediate HumaDutStqWrite HumaDutCsrWrite.
Import NpcNextIndirect.
Local Open Scope Z_scope.

From Huma Require Import HumaDutCsrNormalSkip.
From Huma Require Import HumaDutSqNextCert HumaDutWbRobMask.
Module CsrPathTable.
Record stage:=T {out:Z; p:nat; n:nat; pin:Z; idx:nat; addr:Z; next:Z}.
Definition cert t:=
 row_at cells 491 (idx t)=Some (eqn (pin t) (test (RV.lit 12 (addr t)) (node 216475))) /\
 row_at cells (p t) (n t)=Some (eqn (out t) (VExprBinOp VBinBOr (node (pin t)) (node (next t)))) /\
 ((0<=?addr t)&&(addr t<?4096))=true.
Fixpoint checked u v ts:=
 match ts with []=>u=v |t::tl=>u=out t /\ cert t /\ checked (next t) v tl end.
Definition verify (f:WbRobMask.lookup_fn) pg ix k e:=
 match f pg ix with
 | Some (RV.Eqn j 1 false None x)=>(j =? k) && SqNextCert.same x (RV.resize 1 e)
 | _=>false end.
Lemma verify_ok ps pg ix k e:
 verify (WbRobMask.cache ps) pg ix k e=true -> row_at cells pg ix=Some (eqn k e).
Proof.
 unfold verify. rewrite WbRobMask.cache_ok.
 destruct (row_at cells pg ix) as [[j [|[p0|p0|]|] [] [a|] x]|];try discriminate.
 rewrite andb_true_iff,Z.eqb_eq. intros [-> X]. now rewrite (SqNextCert.sound _ _ X).
Qed.
Fixpoint checks f u v ts:=
 match ts with []=>u=?v |t::tl=>
 (u=?out t) && verify f 491 (idx t) (pin t) (test (RV.lit 12 (addr t)) (node 216475)) &&
 verify f (p t) (n t) (out t) (VExprBinOp VBinBOr (node (pin t)) (node (next t))) &&
 ((0<=?addr t)&&(addr t<?4096)) && checks f (next t) v tl end.
Lemma reflect ps u v ts:checks (WbRobMask.cache ps) u v ts=true -> checked u v ts.
Proof.
 revert u. induction ts as [|t ts IH];intro u;cbn [checks checked].
 - apply Z.eqb_eq.
 - rewrite !andb_true_iff,Z.eqb_eq. intros [[[[E A] B] [X Y]] D].
   exact (conj E (conj (conj (verify_ok _ _ _ _ _ A)
    (conj (verify_ok _ _ _ _ _ B) (proj2 (andb_true_iff _ _) (conj X Y)))) (IH _ D))).
Qed.
Definition present a ts:=existsb (fun t=>addr t=?a) ts.
Definition forwards u v ts:=
 forall d st b, observed d st -> PhysicalGuard.read d st v b ->
 PhysicalGuard.read d st u (present (word st 216475) ts || b).
Lemma chain u v ts:checked u v ts -> forwards u v ts.
Proof.
 revert u. induction ts as [|t ts IH];intros u Q d st b H J.
 - cbn [checked] in Q. subst. exact J.
 - destruct Q as (->&(U&V&R)&K).
   rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in R.
   unfold present. cbn [existsb]. rewrite <-orb_assoc.
   exact (gate_or d st H _ _ _ _ _ _ _ V (CsrNormalSkip.select _ _ _ _ _ _ H U ltac:(lia)) (IH _ K d st b H J)).
Qed.
Lemma append u v w ts ys : forwards u v ts -> forwards v w ys -> forwards u w (ts++ys).
Proof.
 intros P Q d st b H R. unfold present. rewrite existsb_app,<-orb_assoc.
 exact (P d st _ H (Q d st b H R)).
Qed.
End CsrPathTable.
