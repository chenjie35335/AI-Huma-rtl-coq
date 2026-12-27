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
From Huma Require Import HumaDutPtwNextTags HumaDutPtwNextRefFault HumaDutPtwNextRefRoot HumaDutPtwNextRefChild.
Module PtwRefResult.
Import PtwAccess PtwRefFault.
Definition ok x l m :=
  match HumaPtw.sv32_kind x l with
  | HumaPtw.Leaf => PA.permitted x PA.Fetch m false false
  | _ => false
  end.
Definition valid x y m :=
  if HumaWalkChecker.dut_descend x then ok y false m else ok x true m.
(* The checker rejects PPNs beyond 32 physical address bits, and rejects
   U/A/D on a pointer. The DUT still traverses such pointers. *)
Definition supported x y :=
  high x && (if HumaWalkChecker.dut_descend x then negb (HumaPtw.pointer_reserved x) && high y else true).
Lemma fold_result x y m :
  (table x && leaf y false m || leaf x true m) = valid x y m && supported x y.
Proof.
  change (table x && (high y && ok y false m) || high x && ok x true m = valid x y m && supported x y).
  unfold table,valid,supported. destruct (HumaWalkChecker.dut_descend x) eqn:D;[|btauto].
  assert (X:ok x true m=false).
  { unfold HumaWalkChecker.dut_descend in D. rewrite !andb_true_iff,!negb_true_iff in D.
    destruct D as [[[A B] C] E]. unfold ok,HumaPtw.sv32_kind. rewrite A,B,C,E.
    destruct (HumaPtw.pointer_reserved x);reflexivity. }
  rewrite X. btauto.
Qed.
Lemma decision d st m : observed d st -> word st 232776 = PA.mode_code m ->
  flag st 209065=valid (word st 104445) (word st 104515) m && supported (word st 104445) (word st 104515).
Proof.
  intros H M. destruct (PtwRefRoot.circuit _ _ H) as [X T].
  rewrite (proj2 (PtwPhysical.circuit _ _ H)),X,T,(PtwRefChild.circuit _ _ H),M,!shape.
  apply fold_result.
Qed.
Lemma check_result src m : let z:=PtwAligned.packet src true in
  PtwAligned.consistent z (PtwTags.stored_r src true) (PtwTags.stored_v src true) ->
  negb (expected src true PA.Fetch m)=valid (bitSlice z 65 97) (bitSlice z 0 32) m.
Proof.
  intros z (_ & _ & E & _).
  change (bitSlice z 64 65=Z.b2z (HumaWalkChecker.dut_descend (bitSlice z 65 97))) in E.
  unfold expected. fold z. unfold PtwResult.final_pte,PtwResult.upper,valid,ok. rewrite E.
  destruct (HumaWalkChecker.dut_descend _).
  - change (negb (match HumaPtw.sv32_kind (bitSlice z 0 32) false with
      | HumaPtw.Leaf => negb (PA.permitted (bitSlice z 0 32) PA.Fetch m (sum src) (mxr src))
      | _=>true end) = ok (bitSlice z 0 32) false m).
    unfold ok. destruct (HumaPtw.sv32_kind _ _);try reflexivity. rewrite negb_involutive. destruct m;reflexivity.
  - change (negb (match HumaPtw.sv32_kind (bitSlice z 65 97) true with
      | HumaPtw.Leaf => negb (PA.permitted (bitSlice z 65 97) PA.Fetch m (sum src) (mxr src))
      | _=>true end) = ok (bitSlice z 65 97) true m).
    unfold ok. destruct (HumaPtw.sv32_kind _ _);try reflexivity. rewrite negb_involutive. destruct m;reflexivity.
Qed.
End PtwRefResult.
