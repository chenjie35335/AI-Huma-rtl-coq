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
From Huma Require Import HumaDutCsrNormalRef.
From Huma Require Import HumaDutResultCheck.
Module CsrNormalCheck.
Import ResultCheck CsrNormalRef.
Definition row (f:lookup_fn) p (e:RV.equation) :=
 match f (pg p) (ix p),e with
 | Some (RV.Eqn j u false None x),RV.Eqn k v false None y =>
   (j=?k) && (u=?v) && same x y
 | _,_ => false end.
Lemma row_ok m p e : row (cache m) p e=true -> row_at cells (pg p) (ix p)=Some e.
Proof.
 unfold row. rewrite cache_ok.
 destruct (row_at cells _ _) as [[j u [] [a|] x]|];try discriminate.
 destruct e as [k v [] [b|] y];try discriminate.
 rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] H]. now rewrite (sound _ _ H).
Qed.
Definition known (f:lookup_fn) p :=
 match f (pg p) (ix p) with
 | Some (RV.Eqn j u _ None _) => (j=?id p) && (u=?32)
 | _ => false end.
Lemma known_ok m p : known (cache m) p=true -> located (pg p) (ix p) (id p) 32.
Proof.
 unfold known,located. rewrite cache_ok.
 destruct (row_at cells _ _) as [[j u b [a|] y]|];try discriminate.
 now rewrite andb_true_iff,!Z.eqb_eq.
Qed.
Definition check f even (a q:Z) (ids vals:list pin) :=
 let v i:=id (atp ids i) in let x i:=source even (atp vals i) in
 row f (atp ids 0) (Bank.post (v 0%nat) 1 (test (node 216475) (RV.lit 12 a))) &&
 row f (atp ids 1) (Bank.mux (v 1%nat) (v 0%nat) (x 0%nat) (node q)) &&
 row f (atp ids 2) (Bank.mux (v 2%nat) 223308 (node (v 1%nat)) (node q)) &&
 row f (atp ids 3) (Bank.mux (v 3%nat) 96088 (node (v 2%nat)) (node q)) &&
 row f (atp ids 4) (Bank.mux (v 4%nat) 209438 (node (v 3%nat)) (node q)) &&
 row f (atp ids 5) (Bank.mux (v 5%nat) (v 0%nat) (x 1%nat) (node (v 4%nat))) &&
 row f (atp ids 6) (Bank.mux (v 6%nat) 223308 (node (v 5%nat)) (node (v 4%nat))) &&
 row f (atp ids 7) (Bank.mux (v 7%nat) 90726 (node (v 6%nat)) (node (v 4%nat))) &&
 row f (atp ids 8) (Bank.mux (v 8%nat) 98697 (node (v 7%nat)) (node (v 4%nat))) &&
 row f (atp ids 9) (Bank.mux (v 9%nat) 209427 (node (v 8%nat)) (node (v 4%nat))) &&
 row f (atp ids 10) (Bank.mux (v 10%nat) (v 0%nat) (x 2%nat) (node (v 9%nat))) &&
 row f (atp ids 11) (Bank.mux (v 11%nat) 223308 (node (v 10%nat)) (node (v 9%nat))) &&
 row f (atp ids 12) (Bank.mux (v 12%nat) 90726 (node (v 11%nat)) (node (v 9%nat))) &&
 row f (atp ids 13) (Bank.mux (v 13%nat) 98697 (node (v 12%nat)) (node (v 9%nat))) &&
 row f (atp ids 14) (Bank.mux (v 14%nat) 209426 (node (v 13%nat)) (node (v 9%nat))) &&
 row f (atp ids 15) (Bank.mux (v 15%nat) (v 0%nat) (x 3%nat) (node (v 14%nat))) &&
 row f (atp ids 16) (Bank.mux (v 16%nat) 223308 (node (v 15%nat)) (node (v 14%nat))) &&
 row f (atp ids 17) (Bank.mux (v 17%nat) 223394 (node (v 14%nat)) (node (v 16%nat))) &&
 row f (atp ids 18) (Bank.mux (v 18%nat) 209413 (node (v 17%nat)) (node (v 14%nat))) &&
 row f (atp ids 19) (Bank.mux (v 19%nat) (v 0%nat) (x 4%nat) (node (v 18%nat))) &&
 row f (atp ids 20) (Bank.mux (v 20%nat) 223308 (node (v 19%nat)) (node (v 18%nat))) &&
 row f (atp ids 21) (Bank.mux (v 21%nat) 90726 (node (v 20%nat)) (node (v 18%nat))) &&
 row f (atp ids 22) (Bank.mux (v 22%nat) 98697 (node (v 21%nat)) (node (v 18%nat))) &&
 row f (atp ids 23) (Bank.mux (v 23%nat) 209404 (node (v 22%nat)) (node (v 18%nat))) &&
 row f (atp ids 24) (Bank.mux (v 24%nat) (v 0%nat) (x 5%nat) (node (v 23%nat))) &&
 row f (atp ids 25) (Bank.mux (v 25%nat) 223308 (node (v 24%nat)) (node (v 23%nat))) &&
 row f (atp ids 26) (Bank.mux (v 26%nat) 90726 (node (v 25%nat)) (node (v 23%nat))) &&
 row f (atp ids 27) (Bank.mux (v 27%nat) 223326 (node (v 23%nat)) (node (v 26%nat))) &&
 row f (atp ids 28) (Bank.mux (v 28%nat) 209402 (node (v 27%nat)) (node (v 23%nat))) &&
 row f (atp ids 29) (Bank.mux (v 29%nat) 209125 (node (v 28%nat)) (node q)) &&
 row f (atp ids 30) (Bank.mux (v 30%nat) 99521 (node (v 33%nat)) (node (v 29%nat))) &&
 row f (atp ids 31) (Bank.mux (v 31%nat) 104581 (node (v 30%nat)) (node q)) &&
 row f (atp ids 32) (Bank.mux (v 32%nat) 208728 (node (v 34%nat)) (node (v 31%nat))) &&
 known f (atp ids 33) && known f (atp ids 34).
Lemma correct m even a q ids vals :
 check (cache m) even a q ids vals=true -> cone even a q ids vals.
Proof.
 unfold check,cone. intros H.
 repeat match goal with H0: _ && _ = true |- _ => apply andb_true_iff in H0 as [? ?] end.
 repeat first [apply (row_ok m);assumption|apply (known_ok m);assumption|split].
Qed.
End CsrNormalCheck.
