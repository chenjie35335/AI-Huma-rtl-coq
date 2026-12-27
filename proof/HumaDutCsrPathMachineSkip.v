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
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutGrant HumaDutTransactions HumaDutPc HumaDutModeDut HumaDutCsrCause.
Import Transactions.
From Huma Require Import HumaDutCsrNormalStep HumaDutCsrNormalDut HumaDutCsrNormalAlias
  HumaDutCsrNormalInject HumaDutCsrNormalMasks HumaDutModeEvent HumaDutSeqDecode
  HumaDutStatusRef HumaDutStatusBits.
From Huma Require Import HumaDutCsrNormalSkip.
From Huma Require Import HumaDutCsrPathSkip HumaDutResultCheck HumaDutCsrNormalSkip0 HumaDutCsrNormalSkip1 HumaDutCsrNormalSkip2 HumaDutCsrNormalSkip3.
Module CsrPathMachineSkip.
Import CsrNormalSkip.
Definition through k b h c :=
 forall d st z l, observed d st -> (word st 216475<=773 \/ word st 216475=3860) ->
 good d st 32 (node h) z -> good d st 32 (node c) l ->
 good d st 32 (node k) z /\ good d st 32 (node b) l.
Lemma sound ps ts k b h c :
 CsrSkipCheck.check (ResultCheck.cache ps) k b h c ts=true ->
 forallb (fun t=>(773<?a t)&&negb (3860=?a t)) ts=true -> through k b h c.
Proof.
 revert k b. induction ts as [|t ts IH];intros k b A E.
 - cbn [CsrSkipCheck.check] in A. rewrite andb_true_iff,!Z.eqb_eq in A.
   destruct A as [-> ->]. intros d st z l H V Y N. exact (conj Y N).
 - cbn [CsrSkipCheck.check] in A. rewrite !andb_true_iff,!Z.eqb_eq in A.
   destruct A as [[[-> ->] U] L]. apply andb_true_iff in E as [P E].
   rewrite andb_true_iff,Z.ltb_lt,negb_true_iff,Z.eqb_neq in P. intros d st z l H V R W.
   destruct (IH _ _ L E d st z l H V R W) as [Y N].
   destruct (CsrSkipCheck.stage_sound _ _ U) as (T0 & T1 & T2 & B).
  rewrite !andb_true_iff,orb_true_iff,!Z.leb_le,!Z.ltb_lt in B.
  pose proof (select _ _ _ _ _ _ H T0 ltac:(lia)) as F.
  rewrite (proj2 (Z.eqb_neq (a t) (word st 216475)) ltac:(lia)) in F.
  assert (Z0:good d st 32 (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  assert (M:good d st 32 (RV.lit 32 (mask t)) (mask t)) by (split;[lia|reflexivity]).
  split;[exact (mux _ _ H _ _ _ _ _ _ _ _ _ _ T1 ltac:(lia) F Z0 Y)|
    exact (mux _ _ H _ _ _ _ _ _ _ _ _ _ T2 ltac:(lia) F M N)].
Qed.

Definition rows:=
 CsrNormalSkip0.rows0 ++
 CsrNormalSkip0.rows10 ++
 CsrNormalSkip0.rows20 ++
 CsrNormalSkip0.rows30 ++
 CsrNormalSkip0.rows40 ++
 CsrNormalSkip0.rows50 ++
 CsrNormalSkip1.rows0 ++
 CsrNormalSkip1.rows10 ++
 CsrNormalSkip1.rows20 ++
 CsrNormalSkip1.rows30 ++
 CsrNormalSkip1.rows40 ++
 CsrNormalSkip1.rows50 ++
 CsrNormalSkip2.rows0 ++
 CsrNormalSkip2.rows10 ++
 CsrNormalSkip2.rows20 ++
 CsrNormalSkip2.rows30 ++
 CsrNormalSkip2.rows40 ++
 CsrNormalSkip2.rows50 ++
 CsrNormalSkip3.rows0 ++
 CsrNormalSkip3.rows10 ++
 CsrNormalSkip3.rows20 ++
 CsrNormalSkip3.rows30 ++
 CsrNormalSkip3.rows40 ++
 CsrNormalSkip3.rows50.
Local Definition pages := Eval vm_compute in
 let ps := flat_map (fun t=>[p t;q t;r t]) rows in
 let zs:=map Z.of_nat ps in map (fun n=>existsb (Z.eqb (Z.of_nat n)) zs) (seq 0 (S (fold_right Nat.max O ps))).
Lemma all : through 69289 72277 66702 69689.
Proof. apply (sound pages rows);vm_compute;reflexivity. Qed.
Lemma middle d st z l : observed d st -> word st 216475<=773 ->
 good d st 32 (node 66702) z -> good d st 32 (node 69689) l ->
 good d st 32 (node 69289) z /\ good d st 32 (node 72277) l.
Proof. intros H V. exact (all _ _ _ _ H (or_introl V)). Qed.
End CsrPathMachineSkip.
