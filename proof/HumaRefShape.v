(* Structural certificates for the generated reference. Do not reduce
   declsVModuleDecl on the whole state: sequential map updates on 8,521
   unary keys would dominate all proof times. Only the port prefix is small. *)
From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From Huma Require Import HumaWireFrame.
Require RiscvTrans_Verification.
Module RV := RiscvTrans_Verification.
Module RC := RiscvTrans_Circuit.
Import ListNotations.
#[local] Existing Instance HumaWireFrame.native_vids.
#[local] Existing Instance HumaWireFrame.native_vidops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Definition ports_n := N.to_nat 383%N.
Definition bound := N.to_nat 8521%N.
Definition count_n := N.to_nat 8138%N.
Definition port_table p :=
  match declsVAnsiPortDecls p HMapEmpty with Sret a => a | _ => HMapEmpty end.
Definition top_ports :=
  match RC.generated_module with VModuleDeclAnsi _ _ p _ => p end.
Definition port_ids := match port_table top_ports with HMapStr xs => map fst xs | _ => [] end.
Definition scalar_ids := map (fun a => match a with RV.ScalarSignal k _ => k | _ => bound end) RV.settled_signals.
Definition body := items_list RC.generated_items.
Definition vars := firstn count_n body.
Definition assigns := skipn count_n body.
Definition internal := firstn count_n assigns.
Definition external := skipn count_n assigns.
Fixpoint consecutive (start stop : nat) (ids : list nat) :=
  match ids with
  | [] => Nat.eqb start stop
  | x::rest => Nat.eqb x start && consecutive (S start) stop rest
  end.
Definition var_index (i : @VModuleItem nat) :=
  match i with
  | VModuleItemNonPort (VNonPortModuleOrGenerateItem (VModuleOrGenerateItemCommon
    (VModuleCommonItemDecl (VModuleGenItemDeclPkg (VPkgGenItemDeclData
     (VDataDeclVarDecl (VVarDeclOne _ (VVarDeclAssignsOne (VVarDeclAssignVar k _ None))))))))) => k
  | _ => bound
  end.
Definition driver_id (i : @VModuleItem nat) :=
  match assignment i with Some (k,_) => k | _ => bound end.

Lemma port_structure : consecutive 0 ports_n port_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma signal_structure : consecutive 0 bound scalar_ids = true.
Proof. vm_compute. reflexivity. Qed.
Lemma declaration_structure : consecutive ports_n bound (map var_index vars) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma driver_structure : consecutive ports_n bound (map driver_id internal) = true.
Proof. vm_compute. reflexivity. Qed.
