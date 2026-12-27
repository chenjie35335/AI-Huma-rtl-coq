From Coq Require Import btauto.Btauto.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import Frame.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require HumaWalkChecker.

From Huma Require HumaWalkChecker.

From Huma Require Import HumaDutPtwNextAccess.
From Huma Require HumaWalkChecker HumaPtw.
From Huma Require Import HumaDutPtwNextRefFault.
From Huma Require Import HumaDutLoadDecode.
From Coq Require Import btauto.Btauto.
From Huma Require HumaPtw HumaWalkChecker.
From Huma Require Import HumaDutPtwDataFlags HumaDutPtwNextRefResult HumaDutFaultData HumaDutWalkNextGate.
Module PtwDataPermit.
Import PtwAccess PtwRefFault.
Definition ok x l m sr wr :=
 match HumaPtw.sv32_kind x l with
 | HumaPtw.Leaf => PA.permitted x (if wr:bool then PA.StoreData else PA.LoadData) m
    (Z.testbit sr 18) (Z.testbit sr 19)
 | _=>false end.
Definition valid x y m sr wr :=
 if HumaWalkChecker.dut_descend x then ok y false m sr wr else ok x true m sr wr.
Definition pair x y p sr wr:=
 (table x && PtwDataFlags.leaf y false p sr wr) || PtwDataFlags.leaf x true p sr wr.
Lemma shape x l m sr wr :
 PtwDataFlags.leaf x l (PA.mode_code m) sr wr = high x && ok x l m sr wr.
Proof.
 unfold PtwDataFlags.leaf,ok,encoded,HumaPtw.sv32_kind,PA.permitted.
 destruct (Z.testbit x 0),(Z.testbit x 1),(Z.testbit x 2),(Z.testbit x 3);
   cbn [andb orb negb];try reflexivity;
   destruct m,l,wr;cbn [andb orb negb PA.mode_code Z.eqb Pos.eqb];try reflexivity;
   destruct (bitSlice x 10 20=?0),(HumaPtw.pointer_reserved x);cbn [andb orb negb];btauto.
Qed.
Theorem classified x y m sr wr : pair x y (PA.mode_code m) sr wr =
 valid x y m sr wr && PtwRefResult.supported x y.
Proof.
 unfold pair. rewrite !shape. unfold table,valid,PtwRefResult.supported.
 destruct (HumaWalkChecker.dut_descend x) eqn:D;[|btauto].
 assert (X:ok x true m sr wr=false).
 { unfold HumaWalkChecker.dut_descend in D. rewrite !andb_true_iff,!negb_true_iff in D.
   destruct D as [[[A B] C] E]. unfold ok,HumaPtw.sv32_kind. rewrite A,B,C,E.
   destruct (HumaPtw.pointer_reserved x);reflexivity. }
 rewrite X. btauto.
Qed.
Definition allowed st wr :=
 if WalkGate.enabled_d st then
 pair (word st 104268) (word st 104328) (word st 212758) (word st 232778) wr
 else true.
Lemma circuit d st : observed d st -> PhysicalGuard.active st ->
 FaultData.permitted st=allowed st (LoadDecode.writing st).
Proof.
 intros H A. destruct (PtwDataFlags.level_true d st H A) as [X T].
 unfold FaultData.permitted,allowed,pair.
 rewrite X,T,(PtwDataFlags.level_false d st H A).
 destruct (table _);reflexivity.
Qed.
End PtwDataPermit.
