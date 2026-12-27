From Coq Require Import btauto.Btauto.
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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextAddress HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextSelect.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextPacked HumaDutPtwNextSelectCheck
  HumaDutWalkNextBarePhase HumaDutWalkNextBareIdle HumaDutPtwNextLookupRecords.
From Huma Require Import HumaDutPtwNextPpn HumaDutPtwNextResult HumaDutPtwNextPayload
  HumaDutPtwNextAligned HumaDutPtwNextObserved HumaDutPtwNextKeep HumaDutPtwNextValid
  HumaDutPtwNextPage HumaDutPtwNextDirect.
From Huma Require HumaWalkChecker.
From Huma Require Import HumaDutCsrIrq HumaDutPtwNextTranslated.
From Huma Require Import HumaDutPtwNextGate HumaDutPtwNextHit HumaDutPtwNextAccess HumaDutPtwNextPhysical.
From Huma Require HumaWalkChecker HumaPtw HumaPtwAccess.
Module PtwRefFault.
Import PtwAccess.
Definition high x := (bitSlice x 30 32 =? 0).
Definition table x := HumaWalkChecker.dut_descend x && high x && negb (HumaPtw.pointer_reserved x).
Definition leaf x l mode :=
  high x && match HumaPtw.sv32_kind x l with
            | HumaPtw.Leaf => PA.permitted x PA.Fetch mode false false
            | _ => false end.
Definition encoded x :=
  (Z.testbit x 0 && negb (Z.testbit x 2 && negb (Z.testbit x 1))) && high x.
Definition exec x p :=
  (Z.testbit x 0 && negb ((p=?0) && negb (Z.testbit x 4)) &&
    negb ((p=?1) && Z.testbit x 4)) && Z.testbit x 3.
Definition check x (l:bool) p :=
  let ok:=encoded x && (Z.testbit x 1 || Z.testbit x 3) in
  ((if l then ok && (bitSlice x 10 20=?0) else ok) && Z.testbit x 6) && exec x p.
Lemma shape x l mode : check x l (PA.mode_code mode)=leaf x l mode.
Proof.
  unfold check,leaf,exec,encoded,HumaPtw.sv32_kind,PA.permitted.
  destruct mode,l,(Z.testbit x 0),(Z.testbit x 1),(Z.testbit x 2),(Z.testbit x 3);
    cbn [andb orb negb PA.mode_code Z.eqb Pos.eqb];try reflexivity;
    destruct (bitSlice x 10 20=?0),(HumaPtw.pointer_reserved x);cbn [andb orb negb];btauto.
Qed.
Lemma pointer x : (encoded x && negb (Z.testbit x 1 || Z.testbit x 3)) &&
  negb (HumaPtw.pointer_reserved x)=table x.
Proof. unfold encoded,table,HumaWalkChecker.dut_descend. btauto. Qed.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Lemma reduce k p q w e x :
  row_at cells p q=Some (assignment k 1 (VExprUniOp VUniOr e)) ->
  good d st w e x -> PhysicalGuard.read d st k (negb (x=?0)).
Proof.
  intros T [W E]. apply (compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in E. rewrite E.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (negb (x mod 2^w =? 0))))) =
    value 1 (Z.b2z (negb (x =? 0)))).
  rewrite (Z.mod_small _ _ W). destruct (x=?0);reflexivity.
Qed.
Lemma modes :
  PhysicalGuard.read d st 213928 (word st 232776=?0) /\
  PhysicalGuard.read d st 208616 (word st 232776=?1).
Proof.
  split.
  - exact (PtwAccess.zero _ _ H 213928 11 69 232776 846 810 ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto)).
  - exact (PtwHit.equal _ _ H 208616 11 67 2 (node 232776) (RV.lit 2 1) _ 1 ltac:(vm_compute;reflexivity)
      (PhysicalPc.get _ _ H 232776 2 846 810 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity])).
Qed.
End Run.
End PtwRefFault.
