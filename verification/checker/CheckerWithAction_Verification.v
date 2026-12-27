From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Instance native_vids : vid_t_c := {| vid_t := nat |}.
#[local] Instance native_vidops : vid_ops := {| vid_eq_dec := Nat.eq_dec |}.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.


Require Export CheckerWithAction_Circuit.

Require RiscvTrans_Verification.

Load "CheckerWithAction_Notation".

Definition generated_decls := declsVModuleDecl generated_module.

Definition generated_inputs := fst (getIOIds generated_module).

Definition generated_outputs := snd (getIOIds generated_module).

Definition generated_registers : list nat := [(N.to_nat 1077%N)].

Fixpoint state_keys_unique (fields : list (nat * State)) : bool :=
  match fields with
  | [] => true
  | (id, _) :: rest => negb (existsb (fun entry => Nat.eqb id (fst entry)) rest) && state_keys_unique rest
  end.
Definition module_state_shape (state : State) : bool :=
  match state with HMapEmpty => true | HMapStr fields => state_keys_unique fields | _ => false end.
Fixpoint array_keys_unique (fields : list (Z * State)) : bool :=
  match fields with
  | [] => true
  | (id, _) :: rest => negb (existsb (fun entry => Z.eqb id (fst entry)) rest) && array_keys_unique rest
  end.

Inductive SignalShape :=
| ScalarSignal (id : nat) (width : Z)
| ArraySignal (id : nat) (width low : Z) (count : nat).

Definition bits_defined (partial : bool) (width : Z) (value : trsOk State) : bool :=
  match value with
  | Sret (HMapBits b) =>
      (szof b =? width) && Bool.eqb (snof b) false &&
      (0 <=? zof b) && (zof b <? 2 ^ width)
  | Fail _ => partial
  | _ => false
  end.

Definition signal_defined (partial : bool) (state : State) (signal : SignalShape) : bool :=
  match signal with
  | ScalarSignal id width => bits_defined partial width (sfind id state)
  | ArraySignal id width low count =>
      (match sfind id state with
       | Sret (HMapArr elements) =>
           array_keys_unique elements &&
           forallb (fun entry => (low <=? fst entry) &&
                                (fst entry <? low + Z.of_nat count)) elements
       | _ => false
       end) &&
      forallb (fun offset =>
        bits_defined partial width
          (match hfind [HEltVid id; HEltInd (Build_SZ (low + Z.of_nat offset) 32 false)] state with
           | Some value => Sret value
           | None => Fail TrsNotSupported
           end)) (seq 0 count)
  end.

Definition signals_defined (partial : bool) (signals : list SignalShape) (state : State) : bool :=
  module_state_shape state && forallb (signal_defined partial state) signals.

Definition input_signals_0 : list SignalShape := [
  ScalarSignal 0%nat 1 (* clock *);
  ScalarSignal 1%nat 1 (* reset *);
  ScalarSignal 2%nat 1 (* io_mem_read_valid *);
  ScalarSignal 3%nat 32 (* io_mem_read_addr *);
  ScalarSignal 4%nat 6 (* io_mem_read_memWidth *);
  ScalarSignal 5%nat 32 (* io_mem_read_data *);
  ScalarSignal 6%nat 1 (* io_mem_write_valid *);
  ScalarSignal 7%nat 32 (* io_mem_write_addr *);
  ScalarSignal 8%nat 6 (* io_mem_write_memWidth *);
  ScalarSignal 9%nat 32 (* io_mem_write_data *);
  ScalarSignal 10%nat 12 (* io_irqLines *);
  ScalarSignal 11%nat 16 (* io_fence_order *);
  ScalarSignal 12%nat 1 (* io_fence_instruction *);
  ScalarSignal 13%nat 1 (* io_fence_translation *);
  ScalarSignal 14%nat 1 (* io_fence_allVA *);
  ScalarSignal 15%nat 1 (* io_fence_allASID *);
  ScalarSignal 16%nat 20 (* io_fence_vpn *);
  ScalarSignal 17%nat 9 (* io_fence_asid *);
  ScalarSignal 18%nat 1 (* io_tlb_0_valid *);
  ScalarSignal 19%nat 32 (* io_tlb_0_addr *);
  ScalarSignal 20%nat 32 (* io_tlb_0_data *);
  ScalarSignal 21%nat 1 (* io_tlb_1_valid *);
  ScalarSignal 22%nat 32 (* io_tlb_1_addr *);
  ScalarSignal 23%nat 32 (* io_tlb_1_data *);
  ScalarSignal 24%nat 1 (* io_tlb_2_valid *);
  ScalarSignal 25%nat 32 (* io_tlb_2_addr *);
  ScalarSignal 26%nat 32 (* io_tlb_2_data *);
  ScalarSignal 27%nat 1 (* io_tlb_3_valid *);
  ScalarSignal 28%nat 32 (* io_tlb_3_addr *);
  ScalarSignal 29%nat 32 (* io_tlb_3_data *);
  ScalarSignal 30%nat 1 (* io_tlb_4_valid *);
  ScalarSignal 31%nat 32 (* io_tlb_4_addr *);
  ScalarSignal 32%nat 32 (* io_tlb_4_data *);
  ScalarSignal 33%nat 1 (* io_tlb_5_valid *);
  ScalarSignal 34%nat 32 (* io_tlb_5_addr *);
  ScalarSignal 35%nat 32 (* io_tlb_5_data *);
  ScalarSignal 36%nat 1 (* io_fetchPA_valid *);
  ScalarSignal 37%nat 32 (* io_fetchPA_bits *);
  ScalarSignal 38%nat 1 (* io_instCommit_valid *);
  ScalarSignal 39%nat 1 (* io_instCommit_excp *);
  ScalarSignal 40%nat 32 (* io_instCommit_inst *);
  ScalarSignal 41%nat 32 (* io_instCommit_pc *);
  ScalarSignal 42%nat 32 (* io_instCommit_npc *);
  ScalarSignal 43%nat 5 (* io_writeback_rs1Addr *);
  ScalarSignal 44%nat 5 (* io_writeback_rs2Addr *);
  ScalarSignal 45%nat 32 (* io_writeback_rs1Data *);
  ScalarSignal 46%nat 32 (* io_writeback_rs2Data *);
  ScalarSignal 47%nat 1 (* io_writeback_rdWen *);
  ScalarSignal 48%nat 5 (* io_writeback_rdAddr *);
  ScalarSignal 49%nat 32 (* io_writeback_rdData *);
  ScalarSignal 50%nat 2 (* io_privilege_mode *);
  ScalarSignal 51%nat 32 (* io_privilege_csr_mvendorid *);
  ScalarSignal 52%nat 32 (* io_privilege_csr_marchid *);
  ScalarSignal 53%nat 32 (* io_privilege_csr_mimpid *);
  ScalarSignal 54%nat 32 (* io_privilege_csr_mhartid *);
  ScalarSignal 55%nat 32 (* io_privilege_csr_mconfigptr *);
  ScalarSignal 56%nat 32 (* io_privilege_csr_mstatus *);
  ScalarSignal 57%nat 32 (* io_privilege_csr_misa *);
  ScalarSignal 58%nat 32 (* io_privilege_csr_medeleg *);
  ScalarSignal 59%nat 32 (* io_privilege_csr_mideleg *);
  ScalarSignal 60%nat 32 (* io_privilege_csr_mie *);
  ScalarSignal 61%nat 32 (* io_privilege_csr_mtvec *);
  ScalarSignal 62%nat 32 (* io_privilege_csr_mcounteren *);
  ScalarSignal 63%nat 32 (* io_privilege_csr_mstatush *);
  ScalarSignal 64%nat 32 (* io_privilege_csr_medelegh *);
  ScalarSignal 65%nat 32 (* io_privilege_csr_mscratch *);
  ScalarSignal 66%nat 32 (* io_privilege_csr_mepc *);
  ScalarSignal 67%nat 32 (* io_privilege_csr_mcause *);
  ScalarSignal 68%nat 32 (* io_privilege_csr_mip *);
  ScalarSignal 69%nat 32 (* io_privilege_csr_mtval *);
  ScalarSignal 70%nat 32 (* io_privilege_csr_menvcfg *);
  ScalarSignal 71%nat 32 (* io_privilege_csr_menvcfgh *);
  ScalarSignal 72%nat 32 (* io_privilege_csr_mseccfg *);
  ScalarSignal 73%nat 32 (* io_privilege_csr_mseccfgh *);
  ScalarSignal 74%nat 32 (* io_privilege_csr_pmpcfg_0 *);
  ScalarSignal 75%nat 32 (* io_privilege_csr_pmpcfg_1 *);
  ScalarSignal 76%nat 32 (* io_privilege_csr_pmpcfg_2 *);
  ScalarSignal 77%nat 32 (* io_privilege_csr_pmpcfg_3 *);
  ScalarSignal 78%nat 32 (* io_privilege_csr_pmpcfg_4 *);
  ScalarSignal 79%nat 32 (* io_privilege_csr_pmpcfg_5 *);
  ScalarSignal 80%nat 32 (* io_privilege_csr_pmpcfg_6 *);
  ScalarSignal 81%nat 32 (* io_privilege_csr_pmpcfg_7 *);
  ScalarSignal 82%nat 32 (* io_privilege_csr_pmpcfg_8 *);
  ScalarSignal 83%nat 32 (* io_privilege_csr_pmpcfg_9 *);
  ScalarSignal 84%nat 32 (* io_privilege_csr_pmpcfg_10 *);
  ScalarSignal 85%nat 32 (* io_privilege_csr_pmpcfg_11 *);
  ScalarSignal 86%nat 32 (* io_privilege_csr_pmpcfg_12 *);
  ScalarSignal 87%nat 32 (* io_privilege_csr_pmpcfg_13 *);
  ScalarSignal 88%nat 32 (* io_privilege_csr_pmpcfg_14 *);
  ScalarSignal 89%nat 32 (* io_privilege_csr_pmpcfg_15 *);
  ScalarSignal 90%nat 32 (* io_privilege_csr_pmpaddr_0 *);
  ScalarSignal 91%nat 32 (* io_privilege_csr_pmpaddr_1 *);
  ScalarSignal 92%nat 32 (* io_privilege_csr_pmpaddr_2 *);
  ScalarSignal 93%nat 32 (* io_privilege_csr_pmpaddr_3 *);
  ScalarSignal 94%nat 32 (* io_privilege_csr_pmpaddr_4 *);
  ScalarSignal 95%nat 32 (* io_privilege_csr_pmpaddr_5 *);
  ScalarSignal 96%nat 32 (* io_privilege_csr_pmpaddr_6 *);
  ScalarSignal 97%nat 32 (* io_privilege_csr_pmpaddr_7 *);
  ScalarSignal 98%nat 32 (* io_privilege_csr_pmpaddr_8 *);
  ScalarSignal 99%nat 32 (* io_privilege_csr_pmpaddr_9 *);
  ScalarSignal (N.to_nat 100%N) 32 (* io_privilege_csr_pmpaddr_10 *);
  ScalarSignal (N.to_nat 101%N) 32 (* io_privilege_csr_pmpaddr_11 *);
  ScalarSignal (N.to_nat 102%N) 32 (* io_privilege_csr_pmpaddr_12 *);
  ScalarSignal (N.to_nat 103%N) 32 (* io_privilege_csr_pmpaddr_13 *);
  ScalarSignal (N.to_nat 104%N) 32 (* io_privilege_csr_pmpaddr_14 *);
  ScalarSignal (N.to_nat 105%N) 32 (* io_privilege_csr_pmpaddr_15 *);
  ScalarSignal (N.to_nat 106%N) 32 (* io_privilege_csr_pmpaddr_16 *);
  ScalarSignal (N.to_nat 107%N) 32 (* io_privilege_csr_pmpaddr_17 *);
  ScalarSignal (N.to_nat 108%N) 32 (* io_privilege_csr_pmpaddr_18 *);
  ScalarSignal (N.to_nat 109%N) 32 (* io_privilege_csr_pmpaddr_19 *);
  ScalarSignal (N.to_nat 110%N) 32 (* io_privilege_csr_pmpaddr_20 *);
  ScalarSignal (N.to_nat 111%N) 32 (* io_privilege_csr_pmpaddr_21 *);
  ScalarSignal (N.to_nat 112%N) 32 (* io_privilege_csr_pmpaddr_22 *);
  ScalarSignal (N.to_nat 113%N) 32 (* io_privilege_csr_pmpaddr_23 *);
  ScalarSignal (N.to_nat 114%N) 32 (* io_privilege_csr_pmpaddr_24 *);
  ScalarSignal (N.to_nat 115%N) 32 (* io_privilege_csr_pmpaddr_25 *);
  ScalarSignal (N.to_nat 116%N) 32 (* io_privilege_csr_pmpaddr_26 *);
  ScalarSignal (N.to_nat 117%N) 32 (* io_privilege_csr_pmpaddr_27 *);
  ScalarSignal (N.to_nat 118%N) 32 (* io_privilege_csr_pmpaddr_28 *);
  ScalarSignal (N.to_nat 119%N) 32 (* io_privilege_csr_pmpaddr_29 *);
  ScalarSignal (N.to_nat 120%N) 32 (* io_privilege_csr_pmpaddr_30 *);
  ScalarSignal (N.to_nat 121%N) 32 (* io_privilege_csr_pmpaddr_31 *);
  ScalarSignal (N.to_nat 122%N) 32 (* io_privilege_csr_pmpaddr_32 *);
  ScalarSignal (N.to_nat 123%N) 32 (* io_privilege_csr_pmpaddr_33 *);
  ScalarSignal (N.to_nat 124%N) 32 (* io_privilege_csr_pmpaddr_34 *);
  ScalarSignal (N.to_nat 125%N) 32 (* io_privilege_csr_pmpaddr_35 *);
  ScalarSignal (N.to_nat 126%N) 32 (* io_privilege_csr_pmpaddr_36 *);
  ScalarSignal (N.to_nat 127%N) 32 (* io_privilege_csr_pmpaddr_37 *)
].

Definition input_signals_1 : list SignalShape := [
  ScalarSignal (N.to_nat 128%N) 32 (* io_privilege_csr_pmpaddr_38 *);
  ScalarSignal (N.to_nat 129%N) 32 (* io_privilege_csr_pmpaddr_39 *);
  ScalarSignal (N.to_nat 130%N) 32 (* io_privilege_csr_pmpaddr_40 *);
  ScalarSignal (N.to_nat 131%N) 32 (* io_privilege_csr_pmpaddr_41 *);
  ScalarSignal (N.to_nat 132%N) 32 (* io_privilege_csr_pmpaddr_42 *);
  ScalarSignal (N.to_nat 133%N) 32 (* io_privilege_csr_pmpaddr_43 *);
  ScalarSignal (N.to_nat 134%N) 32 (* io_privilege_csr_pmpaddr_44 *);
  ScalarSignal (N.to_nat 135%N) 32 (* io_privilege_csr_pmpaddr_45 *);
  ScalarSignal (N.to_nat 136%N) 32 (* io_privilege_csr_pmpaddr_46 *);
  ScalarSignal (N.to_nat 137%N) 32 (* io_privilege_csr_pmpaddr_47 *);
  ScalarSignal (N.to_nat 138%N) 32 (* io_privilege_csr_pmpaddr_48 *);
  ScalarSignal (N.to_nat 139%N) 32 (* io_privilege_csr_pmpaddr_49 *);
  ScalarSignal (N.to_nat 140%N) 32 (* io_privilege_csr_pmpaddr_50 *);
  ScalarSignal (N.to_nat 141%N) 32 (* io_privilege_csr_pmpaddr_51 *);
  ScalarSignal (N.to_nat 142%N) 32 (* io_privilege_csr_pmpaddr_52 *);
  ScalarSignal (N.to_nat 143%N) 32 (* io_privilege_csr_pmpaddr_53 *);
  ScalarSignal (N.to_nat 144%N) 32 (* io_privilege_csr_pmpaddr_54 *);
  ScalarSignal (N.to_nat 145%N) 32 (* io_privilege_csr_pmpaddr_55 *);
  ScalarSignal (N.to_nat 146%N) 32 (* io_privilege_csr_pmpaddr_56 *);
  ScalarSignal (N.to_nat 147%N) 32 (* io_privilege_csr_pmpaddr_57 *);
  ScalarSignal (N.to_nat 148%N) 32 (* io_privilege_csr_pmpaddr_58 *);
  ScalarSignal (N.to_nat 149%N) 32 (* io_privilege_csr_pmpaddr_59 *);
  ScalarSignal (N.to_nat 150%N) 32 (* io_privilege_csr_pmpaddr_60 *);
  ScalarSignal (N.to_nat 151%N) 32 (* io_privilege_csr_pmpaddr_61 *);
  ScalarSignal (N.to_nat 152%N) 32 (* io_privilege_csr_pmpaddr_62 *);
  ScalarSignal (N.to_nat 153%N) 32 (* io_privilege_csr_pmpaddr_63 *);
  ScalarSignal (N.to_nat 154%N) 32 (* io_privilege_csr_mcycle *);
  ScalarSignal (N.to_nat 155%N) 32 (* io_privilege_csr_minstret *);
  ScalarSignal (N.to_nat 156%N) 32 (* io_privilege_csr_mhpmcounter_0 *);
  ScalarSignal (N.to_nat 157%N) 32 (* io_privilege_csr_mhpmcounter_1 *);
  ScalarSignal (N.to_nat 158%N) 32 (* io_privilege_csr_mhpmcounter_2 *);
  ScalarSignal (N.to_nat 159%N) 32 (* io_privilege_csr_mhpmcounter_3 *);
  ScalarSignal (N.to_nat 160%N) 32 (* io_privilege_csr_mhpmcounter_4 *);
  ScalarSignal (N.to_nat 161%N) 32 (* io_privilege_csr_mhpmcounter_5 *);
  ScalarSignal (N.to_nat 162%N) 32 (* io_privilege_csr_mhpmcounter_6 *);
  ScalarSignal (N.to_nat 163%N) 32 (* io_privilege_csr_mhpmcounter_7 *);
  ScalarSignal (N.to_nat 164%N) 32 (* io_privilege_csr_mhpmcounter_8 *);
  ScalarSignal (N.to_nat 165%N) 32 (* io_privilege_csr_mhpmcounter_9 *);
  ScalarSignal (N.to_nat 166%N) 32 (* io_privilege_csr_mhpmcounter_10 *);
  ScalarSignal (N.to_nat 167%N) 32 (* io_privilege_csr_mhpmcounter_11 *);
  ScalarSignal (N.to_nat 168%N) 32 (* io_privilege_csr_mhpmcounter_12 *);
  ScalarSignal (N.to_nat 169%N) 32 (* io_privilege_csr_mhpmcounter_13 *);
  ScalarSignal (N.to_nat 170%N) 32 (* io_privilege_csr_mhpmcounter_14 *);
  ScalarSignal (N.to_nat 171%N) 32 (* io_privilege_csr_mhpmcounter_15 *);
  ScalarSignal (N.to_nat 172%N) 32 (* io_privilege_csr_mhpmcounter_16 *);
  ScalarSignal (N.to_nat 173%N) 32 (* io_privilege_csr_mhpmcounter_17 *);
  ScalarSignal (N.to_nat 174%N) 32 (* io_privilege_csr_mhpmcounter_18 *);
  ScalarSignal (N.to_nat 175%N) 32 (* io_privilege_csr_mhpmcounter_19 *);
  ScalarSignal (N.to_nat 176%N) 32 (* io_privilege_csr_mhpmcounter_20 *);
  ScalarSignal (N.to_nat 177%N) 32 (* io_privilege_csr_mhpmcounter_21 *);
  ScalarSignal (N.to_nat 178%N) 32 (* io_privilege_csr_mhpmcounter_22 *);
  ScalarSignal (N.to_nat 179%N) 32 (* io_privilege_csr_mhpmcounter_23 *);
  ScalarSignal (N.to_nat 180%N) 32 (* io_privilege_csr_mhpmcounter_24 *);
  ScalarSignal (N.to_nat 181%N) 32 (* io_privilege_csr_mhpmcounter_25 *);
  ScalarSignal (N.to_nat 182%N) 32 (* io_privilege_csr_mhpmcounter_26 *);
  ScalarSignal (N.to_nat 183%N) 32 (* io_privilege_csr_mhpmcounter_27 *);
  ScalarSignal (N.to_nat 184%N) 32 (* io_privilege_csr_mhpmcounter_28 *);
  ScalarSignal (N.to_nat 185%N) 32 (* io_privilege_csr_mcycleh *);
  ScalarSignal (N.to_nat 186%N) 32 (* io_privilege_csr_minstreth *);
  ScalarSignal (N.to_nat 187%N) 32 (* io_privilege_csr_mhpmcounterh_0 *);
  ScalarSignal (N.to_nat 188%N) 32 (* io_privilege_csr_mhpmcounterh_1 *);
  ScalarSignal (N.to_nat 189%N) 32 (* io_privilege_csr_mhpmcounterh_2 *);
  ScalarSignal (N.to_nat 190%N) 32 (* io_privilege_csr_mhpmcounterh_3 *);
  ScalarSignal (N.to_nat 191%N) 32 (* io_privilege_csr_mhpmcounterh_4 *);
  ScalarSignal (N.to_nat 192%N) 32 (* io_privilege_csr_mhpmcounterh_5 *);
  ScalarSignal (N.to_nat 193%N) 32 (* io_privilege_csr_mhpmcounterh_6 *);
  ScalarSignal (N.to_nat 194%N) 32 (* io_privilege_csr_mhpmcounterh_7 *);
  ScalarSignal (N.to_nat 195%N) 32 (* io_privilege_csr_mhpmcounterh_8 *);
  ScalarSignal (N.to_nat 196%N) 32 (* io_privilege_csr_mhpmcounterh_9 *);
  ScalarSignal (N.to_nat 197%N) 32 (* io_privilege_csr_mhpmcounterh_10 *);
  ScalarSignal (N.to_nat 198%N) 32 (* io_privilege_csr_mhpmcounterh_11 *);
  ScalarSignal (N.to_nat 199%N) 32 (* io_privilege_csr_mhpmcounterh_12 *);
  ScalarSignal (N.to_nat 200%N) 32 (* io_privilege_csr_mhpmcounterh_13 *);
  ScalarSignal (N.to_nat 201%N) 32 (* io_privilege_csr_mhpmcounterh_14 *);
  ScalarSignal (N.to_nat 202%N) 32 (* io_privilege_csr_mhpmcounterh_15 *);
  ScalarSignal (N.to_nat 203%N) 32 (* io_privilege_csr_mhpmcounterh_16 *);
  ScalarSignal (N.to_nat 204%N) 32 (* io_privilege_csr_mhpmcounterh_17 *);
  ScalarSignal (N.to_nat 205%N) 32 (* io_privilege_csr_mhpmcounterh_18 *);
  ScalarSignal (N.to_nat 206%N) 32 (* io_privilege_csr_mhpmcounterh_19 *);
  ScalarSignal (N.to_nat 207%N) 32 (* io_privilege_csr_mhpmcounterh_20 *);
  ScalarSignal (N.to_nat 208%N) 32 (* io_privilege_csr_mhpmcounterh_21 *);
  ScalarSignal (N.to_nat 209%N) 32 (* io_privilege_csr_mhpmcounterh_22 *);
  ScalarSignal (N.to_nat 210%N) 32 (* io_privilege_csr_mhpmcounterh_23 *);
  ScalarSignal (N.to_nat 211%N) 32 (* io_privilege_csr_mhpmcounterh_24 *);
  ScalarSignal (N.to_nat 212%N) 32 (* io_privilege_csr_mhpmcounterh_25 *);
  ScalarSignal (N.to_nat 213%N) 32 (* io_privilege_csr_mhpmcounterh_26 *);
  ScalarSignal (N.to_nat 214%N) 32 (* io_privilege_csr_mhpmcounterh_27 *);
  ScalarSignal (N.to_nat 215%N) 32 (* io_privilege_csr_mhpmcounterh_28 *);
  ScalarSignal (N.to_nat 216%N) 32 (* io_privilege_csr_mcountinhibit *);
  ScalarSignal (N.to_nat 217%N) 32 (* io_privilege_csr_mhpmevent_0 *);
  ScalarSignal (N.to_nat 218%N) 32 (* io_privilege_csr_mhpmevent_1 *);
  ScalarSignal (N.to_nat 219%N) 32 (* io_privilege_csr_mhpmevent_2 *);
  ScalarSignal (N.to_nat 220%N) 32 (* io_privilege_csr_mhpmevent_3 *);
  ScalarSignal (N.to_nat 221%N) 32 (* io_privilege_csr_mhpmevent_4 *);
  ScalarSignal (N.to_nat 222%N) 32 (* io_privilege_csr_mhpmevent_5 *);
  ScalarSignal (N.to_nat 223%N) 32 (* io_privilege_csr_mhpmevent_6 *);
  ScalarSignal (N.to_nat 224%N) 32 (* io_privilege_csr_mhpmevent_7 *);
  ScalarSignal (N.to_nat 225%N) 32 (* io_privilege_csr_mhpmevent_8 *);
  ScalarSignal (N.to_nat 226%N) 32 (* io_privilege_csr_mhpmevent_9 *);
  ScalarSignal (N.to_nat 227%N) 32 (* io_privilege_csr_mhpmevent_10 *);
  ScalarSignal (N.to_nat 228%N) 32 (* io_privilege_csr_mhpmevent_11 *);
  ScalarSignal (N.to_nat 229%N) 32 (* io_privilege_csr_mhpmevent_12 *);
  ScalarSignal (N.to_nat 230%N) 32 (* io_privilege_csr_mhpmevent_13 *);
  ScalarSignal (N.to_nat 231%N) 32 (* io_privilege_csr_mhpmevent_14 *);
  ScalarSignal (N.to_nat 232%N) 32 (* io_privilege_csr_mhpmevent_15 *);
  ScalarSignal (N.to_nat 233%N) 32 (* io_privilege_csr_mhpmevent_16 *);
  ScalarSignal (N.to_nat 234%N) 32 (* io_privilege_csr_mhpmevent_17 *);
  ScalarSignal (N.to_nat 235%N) 32 (* io_privilege_csr_mhpmevent_18 *);
  ScalarSignal (N.to_nat 236%N) 32 (* io_privilege_csr_mhpmevent_19 *);
  ScalarSignal (N.to_nat 237%N) 32 (* io_privilege_csr_mhpmevent_20 *);
  ScalarSignal (N.to_nat 238%N) 32 (* io_privilege_csr_mhpmevent_21 *);
  ScalarSignal (N.to_nat 239%N) 32 (* io_privilege_csr_mhpmevent_22 *);
  ScalarSignal (N.to_nat 240%N) 32 (* io_privilege_csr_mhpmevent_23 *);
  ScalarSignal (N.to_nat 241%N) 32 (* io_privilege_csr_mhpmevent_24 *);
  ScalarSignal (N.to_nat 242%N) 32 (* io_privilege_csr_mhpmevent_25 *);
  ScalarSignal (N.to_nat 243%N) 32 (* io_privilege_csr_mhpmevent_26 *);
  ScalarSignal (N.to_nat 244%N) 32 (* io_privilege_csr_mhpmevent_27 *);
  ScalarSignal (N.to_nat 245%N) 32 (* io_privilege_csr_mhpmevent_28 *);
  ScalarSignal (N.to_nat 246%N) 32 (* io_privilege_csr_mhpmeventh_0 *);
  ScalarSignal (N.to_nat 247%N) 32 (* io_privilege_csr_mhpmeventh_1 *);
  ScalarSignal (N.to_nat 248%N) 32 (* io_privilege_csr_mhpmeventh_2 *);
  ScalarSignal (N.to_nat 249%N) 32 (* io_privilege_csr_mhpmeventh_3 *);
  ScalarSignal (N.to_nat 250%N) 32 (* io_privilege_csr_mhpmeventh_4 *);
  ScalarSignal (N.to_nat 251%N) 32 (* io_privilege_csr_mhpmeventh_5 *);
  ScalarSignal (N.to_nat 252%N) 32 (* io_privilege_csr_mhpmeventh_6 *);
  ScalarSignal (N.to_nat 253%N) 32 (* io_privilege_csr_mhpmeventh_7 *);
  ScalarSignal (N.to_nat 254%N) 32 (* io_privilege_csr_mhpmeventh_8 *);
  ScalarSignal (N.to_nat 255%N) 32 (* io_privilege_csr_mhpmeventh_9 *)
].

Definition input_signals_2 : list SignalShape := [
  ScalarSignal (N.to_nat 256%N) 32 (* io_privilege_csr_mhpmeventh_10 *);
  ScalarSignal (N.to_nat 257%N) 32 (* io_privilege_csr_mhpmeventh_11 *);
  ScalarSignal (N.to_nat 258%N) 32 (* io_privilege_csr_mhpmeventh_12 *);
  ScalarSignal (N.to_nat 259%N) 32 (* io_privilege_csr_mhpmeventh_13 *);
  ScalarSignal (N.to_nat 260%N) 32 (* io_privilege_csr_mhpmeventh_14 *);
  ScalarSignal (N.to_nat 261%N) 32 (* io_privilege_csr_mhpmeventh_15 *);
  ScalarSignal (N.to_nat 262%N) 32 (* io_privilege_csr_mhpmeventh_16 *);
  ScalarSignal (N.to_nat 263%N) 32 (* io_privilege_csr_mhpmeventh_17 *);
  ScalarSignal (N.to_nat 264%N) 32 (* io_privilege_csr_mhpmeventh_18 *);
  ScalarSignal (N.to_nat 265%N) 32 (* io_privilege_csr_mhpmeventh_19 *);
  ScalarSignal (N.to_nat 266%N) 32 (* io_privilege_csr_mhpmeventh_20 *);
  ScalarSignal (N.to_nat 267%N) 32 (* io_privilege_csr_mhpmeventh_21 *);
  ScalarSignal (N.to_nat 268%N) 32 (* io_privilege_csr_mhpmeventh_22 *);
  ScalarSignal (N.to_nat 269%N) 32 (* io_privilege_csr_mhpmeventh_23 *);
  ScalarSignal (N.to_nat 270%N) 32 (* io_privilege_csr_mhpmeventh_24 *);
  ScalarSignal (N.to_nat 271%N) 32 (* io_privilege_csr_mhpmeventh_25 *);
  ScalarSignal (N.to_nat 272%N) 32 (* io_privilege_csr_mhpmeventh_26 *);
  ScalarSignal (N.to_nat 273%N) 32 (* io_privilege_csr_mhpmeventh_27 *);
  ScalarSignal (N.to_nat 274%N) 32 (* io_privilege_csr_mhpmeventh_28 *);
  ScalarSignal (N.to_nat 275%N) 32 (* io_privilege_csr_stvec *);
  ScalarSignal (N.to_nat 276%N) 32 (* io_privilege_csr_scounteren *);
  ScalarSignal (N.to_nat 277%N) 32 (* io_privilege_csr_senvcfg *);
  ScalarSignal (N.to_nat 278%N) 32 (* io_privilege_csr_scountinhibit *);
  ScalarSignal (N.to_nat 279%N) 32 (* io_privilege_csr_sscratch *);
  ScalarSignal (N.to_nat 280%N) 32 (* io_privilege_csr_sepc *);
  ScalarSignal (N.to_nat 281%N) 32 (* io_privilege_csr_scause *);
  ScalarSignal (N.to_nat 282%N) 32 (* io_privilege_csr_stval *);
  ScalarSignal (N.to_nat 283%N) 32 (* io_privilege_csr_satp *);
  ScalarSignal (N.to_nat 284%N) 32 (* io_privilege_csr_stimecmp *);
  ScalarSignal (N.to_nat 285%N) 32 (* io_privilege_csr_stimecmph *);
  ScalarSignal (N.to_nat 286%N) 2 (* io_nextPrivilege_mode *);
  ScalarSignal (N.to_nat 287%N) 32 (* io_nextPrivilege_csr_mvendorid *);
  ScalarSignal (N.to_nat 288%N) 32 (* io_nextPrivilege_csr_marchid *);
  ScalarSignal (N.to_nat 289%N) 32 (* io_nextPrivilege_csr_mimpid *);
  ScalarSignal (N.to_nat 290%N) 32 (* io_nextPrivilege_csr_mhartid *);
  ScalarSignal (N.to_nat 291%N) 32 (* io_nextPrivilege_csr_mconfigptr *);
  ScalarSignal (N.to_nat 292%N) 32 (* io_nextPrivilege_csr_mstatus *);
  ScalarSignal (N.to_nat 293%N) 32 (* io_nextPrivilege_csr_misa *);
  ScalarSignal (N.to_nat 294%N) 32 (* io_nextPrivilege_csr_medeleg *);
  ScalarSignal (N.to_nat 295%N) 32 (* io_nextPrivilege_csr_mideleg *);
  ScalarSignal (N.to_nat 296%N) 32 (* io_nextPrivilege_csr_mie *);
  ScalarSignal (N.to_nat 297%N) 32 (* io_nextPrivilege_csr_mtvec *);
  ScalarSignal (N.to_nat 298%N) 32 (* io_nextPrivilege_csr_mcounteren *);
  ScalarSignal (N.to_nat 299%N) 32 (* io_nextPrivilege_csr_mstatush *);
  ScalarSignal (N.to_nat 300%N) 32 (* io_nextPrivilege_csr_medelegh *);
  ScalarSignal (N.to_nat 301%N) 32 (* io_nextPrivilege_csr_mscratch *);
  ScalarSignal (N.to_nat 302%N) 32 (* io_nextPrivilege_csr_mepc *);
  ScalarSignal (N.to_nat 303%N) 32 (* io_nextPrivilege_csr_mcause *);
  ScalarSignal (N.to_nat 304%N) 32 (* io_nextPrivilege_csr_mip *);
  ScalarSignal (N.to_nat 305%N) 32 (* io_nextPrivilege_csr_mtval *);
  ScalarSignal (N.to_nat 306%N) 32 (* io_nextPrivilege_csr_menvcfg *);
  ScalarSignal (N.to_nat 307%N) 32 (* io_nextPrivilege_csr_menvcfgh *);
  ScalarSignal (N.to_nat 308%N) 32 (* io_nextPrivilege_csr_mseccfg *);
  ScalarSignal (N.to_nat 309%N) 32 (* io_nextPrivilege_csr_mseccfgh *);
  ScalarSignal (N.to_nat 310%N) 32 (* io_nextPrivilege_csr_pmpcfg_0 *);
  ScalarSignal (N.to_nat 311%N) 32 (* io_nextPrivilege_csr_pmpcfg_1 *);
  ScalarSignal (N.to_nat 312%N) 32 (* io_nextPrivilege_csr_pmpcfg_2 *);
  ScalarSignal (N.to_nat 313%N) 32 (* io_nextPrivilege_csr_pmpcfg_3 *);
  ScalarSignal (N.to_nat 314%N) 32 (* io_nextPrivilege_csr_pmpcfg_4 *);
  ScalarSignal (N.to_nat 315%N) 32 (* io_nextPrivilege_csr_pmpcfg_5 *);
  ScalarSignal (N.to_nat 316%N) 32 (* io_nextPrivilege_csr_pmpcfg_6 *);
  ScalarSignal (N.to_nat 317%N) 32 (* io_nextPrivilege_csr_pmpcfg_7 *);
  ScalarSignal (N.to_nat 318%N) 32 (* io_nextPrivilege_csr_pmpcfg_8 *);
  ScalarSignal (N.to_nat 319%N) 32 (* io_nextPrivilege_csr_pmpcfg_9 *);
  ScalarSignal (N.to_nat 320%N) 32 (* io_nextPrivilege_csr_pmpcfg_10 *);
  ScalarSignal (N.to_nat 321%N) 32 (* io_nextPrivilege_csr_pmpcfg_11 *);
  ScalarSignal (N.to_nat 322%N) 32 (* io_nextPrivilege_csr_pmpcfg_12 *);
  ScalarSignal (N.to_nat 323%N) 32 (* io_nextPrivilege_csr_pmpcfg_13 *);
  ScalarSignal (N.to_nat 324%N) 32 (* io_nextPrivilege_csr_pmpcfg_14 *);
  ScalarSignal (N.to_nat 325%N) 32 (* io_nextPrivilege_csr_pmpcfg_15 *);
  ScalarSignal (N.to_nat 326%N) 32 (* io_nextPrivilege_csr_pmpaddr_0 *);
  ScalarSignal (N.to_nat 327%N) 32 (* io_nextPrivilege_csr_pmpaddr_1 *);
  ScalarSignal (N.to_nat 328%N) 32 (* io_nextPrivilege_csr_pmpaddr_2 *);
  ScalarSignal (N.to_nat 329%N) 32 (* io_nextPrivilege_csr_pmpaddr_3 *);
  ScalarSignal (N.to_nat 330%N) 32 (* io_nextPrivilege_csr_pmpaddr_4 *);
  ScalarSignal (N.to_nat 331%N) 32 (* io_nextPrivilege_csr_pmpaddr_5 *);
  ScalarSignal (N.to_nat 332%N) 32 (* io_nextPrivilege_csr_pmpaddr_6 *);
  ScalarSignal (N.to_nat 333%N) 32 (* io_nextPrivilege_csr_pmpaddr_7 *);
  ScalarSignal (N.to_nat 334%N) 32 (* io_nextPrivilege_csr_pmpaddr_8 *);
  ScalarSignal (N.to_nat 335%N) 32 (* io_nextPrivilege_csr_pmpaddr_9 *);
  ScalarSignal (N.to_nat 336%N) 32 (* io_nextPrivilege_csr_pmpaddr_10 *);
  ScalarSignal (N.to_nat 337%N) 32 (* io_nextPrivilege_csr_pmpaddr_11 *);
  ScalarSignal (N.to_nat 338%N) 32 (* io_nextPrivilege_csr_pmpaddr_12 *);
  ScalarSignal (N.to_nat 339%N) 32 (* io_nextPrivilege_csr_pmpaddr_13 *);
  ScalarSignal (N.to_nat 340%N) 32 (* io_nextPrivilege_csr_pmpaddr_14 *);
  ScalarSignal (N.to_nat 341%N) 32 (* io_nextPrivilege_csr_pmpaddr_15 *);
  ScalarSignal (N.to_nat 342%N) 32 (* io_nextPrivilege_csr_pmpaddr_16 *);
  ScalarSignal (N.to_nat 343%N) 32 (* io_nextPrivilege_csr_pmpaddr_17 *);
  ScalarSignal (N.to_nat 344%N) 32 (* io_nextPrivilege_csr_pmpaddr_18 *);
  ScalarSignal (N.to_nat 345%N) 32 (* io_nextPrivilege_csr_pmpaddr_19 *);
  ScalarSignal (N.to_nat 346%N) 32 (* io_nextPrivilege_csr_pmpaddr_20 *);
  ScalarSignal (N.to_nat 347%N) 32 (* io_nextPrivilege_csr_pmpaddr_21 *);
  ScalarSignal (N.to_nat 348%N) 32 (* io_nextPrivilege_csr_pmpaddr_22 *);
  ScalarSignal (N.to_nat 349%N) 32 (* io_nextPrivilege_csr_pmpaddr_23 *);
  ScalarSignal (N.to_nat 350%N) 32 (* io_nextPrivilege_csr_pmpaddr_24 *);
  ScalarSignal (N.to_nat 351%N) 32 (* io_nextPrivilege_csr_pmpaddr_25 *);
  ScalarSignal (N.to_nat 352%N) 32 (* io_nextPrivilege_csr_pmpaddr_26 *);
  ScalarSignal (N.to_nat 353%N) 32 (* io_nextPrivilege_csr_pmpaddr_27 *);
  ScalarSignal (N.to_nat 354%N) 32 (* io_nextPrivilege_csr_pmpaddr_28 *);
  ScalarSignal (N.to_nat 355%N) 32 (* io_nextPrivilege_csr_pmpaddr_29 *);
  ScalarSignal (N.to_nat 356%N) 32 (* io_nextPrivilege_csr_pmpaddr_30 *);
  ScalarSignal (N.to_nat 357%N) 32 (* io_nextPrivilege_csr_pmpaddr_31 *);
  ScalarSignal (N.to_nat 358%N) 32 (* io_nextPrivilege_csr_pmpaddr_32 *);
  ScalarSignal (N.to_nat 359%N) 32 (* io_nextPrivilege_csr_pmpaddr_33 *);
  ScalarSignal (N.to_nat 360%N) 32 (* io_nextPrivilege_csr_pmpaddr_34 *);
  ScalarSignal (N.to_nat 361%N) 32 (* io_nextPrivilege_csr_pmpaddr_35 *);
  ScalarSignal (N.to_nat 362%N) 32 (* io_nextPrivilege_csr_pmpaddr_36 *);
  ScalarSignal (N.to_nat 363%N) 32 (* io_nextPrivilege_csr_pmpaddr_37 *);
  ScalarSignal (N.to_nat 364%N) 32 (* io_nextPrivilege_csr_pmpaddr_38 *);
  ScalarSignal (N.to_nat 365%N) 32 (* io_nextPrivilege_csr_pmpaddr_39 *);
  ScalarSignal (N.to_nat 366%N) 32 (* io_nextPrivilege_csr_pmpaddr_40 *);
  ScalarSignal (N.to_nat 367%N) 32 (* io_nextPrivilege_csr_pmpaddr_41 *);
  ScalarSignal (N.to_nat 368%N) 32 (* io_nextPrivilege_csr_pmpaddr_42 *);
  ScalarSignal (N.to_nat 369%N) 32 (* io_nextPrivilege_csr_pmpaddr_43 *);
  ScalarSignal (N.to_nat 370%N) 32 (* io_nextPrivilege_csr_pmpaddr_44 *);
  ScalarSignal (N.to_nat 371%N) 32 (* io_nextPrivilege_csr_pmpaddr_45 *);
  ScalarSignal (N.to_nat 372%N) 32 (* io_nextPrivilege_csr_pmpaddr_46 *);
  ScalarSignal (N.to_nat 373%N) 32 (* io_nextPrivilege_csr_pmpaddr_47 *);
  ScalarSignal (N.to_nat 374%N) 32 (* io_nextPrivilege_csr_pmpaddr_48 *);
  ScalarSignal (N.to_nat 375%N) 32 (* io_nextPrivilege_csr_pmpaddr_49 *);
  ScalarSignal (N.to_nat 376%N) 32 (* io_nextPrivilege_csr_pmpaddr_50 *);
  ScalarSignal (N.to_nat 377%N) 32 (* io_nextPrivilege_csr_pmpaddr_51 *);
  ScalarSignal (N.to_nat 378%N) 32 (* io_nextPrivilege_csr_pmpaddr_52 *);
  ScalarSignal (N.to_nat 379%N) 32 (* io_nextPrivilege_csr_pmpaddr_53 *);
  ScalarSignal (N.to_nat 380%N) 32 (* io_nextPrivilege_csr_pmpaddr_54 *);
  ScalarSignal (N.to_nat 381%N) 32 (* io_nextPrivilege_csr_pmpaddr_55 *);
  ScalarSignal (N.to_nat 382%N) 32 (* io_nextPrivilege_csr_pmpaddr_56 *);
  ScalarSignal (N.to_nat 383%N) 32 (* io_nextPrivilege_csr_pmpaddr_57 *)
].

Definition input_signals_3 : list SignalShape := [
  ScalarSignal (N.to_nat 384%N) 32 (* io_nextPrivilege_csr_pmpaddr_58 *);
  ScalarSignal (N.to_nat 385%N) 32 (* io_nextPrivilege_csr_pmpaddr_59 *);
  ScalarSignal (N.to_nat 386%N) 32 (* io_nextPrivilege_csr_pmpaddr_60 *);
  ScalarSignal (N.to_nat 387%N) 32 (* io_nextPrivilege_csr_pmpaddr_61 *);
  ScalarSignal (N.to_nat 388%N) 32 (* io_nextPrivilege_csr_pmpaddr_62 *);
  ScalarSignal (N.to_nat 389%N) 32 (* io_nextPrivilege_csr_pmpaddr_63 *);
  ScalarSignal (N.to_nat 390%N) 32 (* io_nextPrivilege_csr_mcycle *);
  ScalarSignal (N.to_nat 391%N) 32 (* io_nextPrivilege_csr_minstret *);
  ScalarSignal (N.to_nat 392%N) 32 (* io_nextPrivilege_csr_mhpmcounter_0 *);
  ScalarSignal (N.to_nat 393%N) 32 (* io_nextPrivilege_csr_mhpmcounter_1 *);
  ScalarSignal (N.to_nat 394%N) 32 (* io_nextPrivilege_csr_mhpmcounter_2 *);
  ScalarSignal (N.to_nat 395%N) 32 (* io_nextPrivilege_csr_mhpmcounter_3 *);
  ScalarSignal (N.to_nat 396%N) 32 (* io_nextPrivilege_csr_mhpmcounter_4 *);
  ScalarSignal (N.to_nat 397%N) 32 (* io_nextPrivilege_csr_mhpmcounter_5 *);
  ScalarSignal (N.to_nat 398%N) 32 (* io_nextPrivilege_csr_mhpmcounter_6 *);
  ScalarSignal (N.to_nat 399%N) 32 (* io_nextPrivilege_csr_mhpmcounter_7 *);
  ScalarSignal (N.to_nat 400%N) 32 (* io_nextPrivilege_csr_mhpmcounter_8 *);
  ScalarSignal (N.to_nat 401%N) 32 (* io_nextPrivilege_csr_mhpmcounter_9 *);
  ScalarSignal (N.to_nat 402%N) 32 (* io_nextPrivilege_csr_mhpmcounter_10 *);
  ScalarSignal (N.to_nat 403%N) 32 (* io_nextPrivilege_csr_mhpmcounter_11 *);
  ScalarSignal (N.to_nat 404%N) 32 (* io_nextPrivilege_csr_mhpmcounter_12 *);
  ScalarSignal (N.to_nat 405%N) 32 (* io_nextPrivilege_csr_mhpmcounter_13 *);
  ScalarSignal (N.to_nat 406%N) 32 (* io_nextPrivilege_csr_mhpmcounter_14 *);
  ScalarSignal (N.to_nat 407%N) 32 (* io_nextPrivilege_csr_mhpmcounter_15 *);
  ScalarSignal (N.to_nat 408%N) 32 (* io_nextPrivilege_csr_mhpmcounter_16 *);
  ScalarSignal (N.to_nat 409%N) 32 (* io_nextPrivilege_csr_mhpmcounter_17 *);
  ScalarSignal (N.to_nat 410%N) 32 (* io_nextPrivilege_csr_mhpmcounter_18 *);
  ScalarSignal (N.to_nat 411%N) 32 (* io_nextPrivilege_csr_mhpmcounter_19 *);
  ScalarSignal (N.to_nat 412%N) 32 (* io_nextPrivilege_csr_mhpmcounter_20 *);
  ScalarSignal (N.to_nat 413%N) 32 (* io_nextPrivilege_csr_mhpmcounter_21 *);
  ScalarSignal (N.to_nat 414%N) 32 (* io_nextPrivilege_csr_mhpmcounter_22 *);
  ScalarSignal (N.to_nat 415%N) 32 (* io_nextPrivilege_csr_mhpmcounter_23 *);
  ScalarSignal (N.to_nat 416%N) 32 (* io_nextPrivilege_csr_mhpmcounter_24 *);
  ScalarSignal (N.to_nat 417%N) 32 (* io_nextPrivilege_csr_mhpmcounter_25 *);
  ScalarSignal (N.to_nat 418%N) 32 (* io_nextPrivilege_csr_mhpmcounter_26 *);
  ScalarSignal (N.to_nat 419%N) 32 (* io_nextPrivilege_csr_mhpmcounter_27 *);
  ScalarSignal (N.to_nat 420%N) 32 (* io_nextPrivilege_csr_mhpmcounter_28 *);
  ScalarSignal (N.to_nat 421%N) 32 (* io_nextPrivilege_csr_mcycleh *);
  ScalarSignal (N.to_nat 422%N) 32 (* io_nextPrivilege_csr_minstreth *);
  ScalarSignal (N.to_nat 423%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_0 *);
  ScalarSignal (N.to_nat 424%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_1 *);
  ScalarSignal (N.to_nat 425%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_2 *);
  ScalarSignal (N.to_nat 426%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_3 *);
  ScalarSignal (N.to_nat 427%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_4 *);
  ScalarSignal (N.to_nat 428%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_5 *);
  ScalarSignal (N.to_nat 429%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_6 *);
  ScalarSignal (N.to_nat 430%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_7 *);
  ScalarSignal (N.to_nat 431%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_8 *);
  ScalarSignal (N.to_nat 432%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_9 *);
  ScalarSignal (N.to_nat 433%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_10 *);
  ScalarSignal (N.to_nat 434%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_11 *);
  ScalarSignal (N.to_nat 435%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_12 *);
  ScalarSignal (N.to_nat 436%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_13 *);
  ScalarSignal (N.to_nat 437%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_14 *);
  ScalarSignal (N.to_nat 438%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_15 *);
  ScalarSignal (N.to_nat 439%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_16 *);
  ScalarSignal (N.to_nat 440%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_17 *);
  ScalarSignal (N.to_nat 441%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_18 *);
  ScalarSignal (N.to_nat 442%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_19 *);
  ScalarSignal (N.to_nat 443%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_20 *);
  ScalarSignal (N.to_nat 444%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_21 *);
  ScalarSignal (N.to_nat 445%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_22 *);
  ScalarSignal (N.to_nat 446%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_23 *);
  ScalarSignal (N.to_nat 447%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_24 *);
  ScalarSignal (N.to_nat 448%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_25 *);
  ScalarSignal (N.to_nat 449%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_26 *);
  ScalarSignal (N.to_nat 450%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_27 *);
  ScalarSignal (N.to_nat 451%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_28 *);
  ScalarSignal (N.to_nat 452%N) 32 (* io_nextPrivilege_csr_mcountinhibit *);
  ScalarSignal (N.to_nat 453%N) 32 (* io_nextPrivilege_csr_mhpmevent_0 *);
  ScalarSignal (N.to_nat 454%N) 32 (* io_nextPrivilege_csr_mhpmevent_1 *);
  ScalarSignal (N.to_nat 455%N) 32 (* io_nextPrivilege_csr_mhpmevent_2 *);
  ScalarSignal (N.to_nat 456%N) 32 (* io_nextPrivilege_csr_mhpmevent_3 *);
  ScalarSignal (N.to_nat 457%N) 32 (* io_nextPrivilege_csr_mhpmevent_4 *);
  ScalarSignal (N.to_nat 458%N) 32 (* io_nextPrivilege_csr_mhpmevent_5 *);
  ScalarSignal (N.to_nat 459%N) 32 (* io_nextPrivilege_csr_mhpmevent_6 *);
  ScalarSignal (N.to_nat 460%N) 32 (* io_nextPrivilege_csr_mhpmevent_7 *);
  ScalarSignal (N.to_nat 461%N) 32 (* io_nextPrivilege_csr_mhpmevent_8 *);
  ScalarSignal (N.to_nat 462%N) 32 (* io_nextPrivilege_csr_mhpmevent_9 *);
  ScalarSignal (N.to_nat 463%N) 32 (* io_nextPrivilege_csr_mhpmevent_10 *);
  ScalarSignal (N.to_nat 464%N) 32 (* io_nextPrivilege_csr_mhpmevent_11 *);
  ScalarSignal (N.to_nat 465%N) 32 (* io_nextPrivilege_csr_mhpmevent_12 *);
  ScalarSignal (N.to_nat 466%N) 32 (* io_nextPrivilege_csr_mhpmevent_13 *);
  ScalarSignal (N.to_nat 467%N) 32 (* io_nextPrivilege_csr_mhpmevent_14 *);
  ScalarSignal (N.to_nat 468%N) 32 (* io_nextPrivilege_csr_mhpmevent_15 *);
  ScalarSignal (N.to_nat 469%N) 32 (* io_nextPrivilege_csr_mhpmevent_16 *);
  ScalarSignal (N.to_nat 470%N) 32 (* io_nextPrivilege_csr_mhpmevent_17 *);
  ScalarSignal (N.to_nat 471%N) 32 (* io_nextPrivilege_csr_mhpmevent_18 *);
  ScalarSignal (N.to_nat 472%N) 32 (* io_nextPrivilege_csr_mhpmevent_19 *);
  ScalarSignal (N.to_nat 473%N) 32 (* io_nextPrivilege_csr_mhpmevent_20 *);
  ScalarSignal (N.to_nat 474%N) 32 (* io_nextPrivilege_csr_mhpmevent_21 *);
  ScalarSignal (N.to_nat 475%N) 32 (* io_nextPrivilege_csr_mhpmevent_22 *);
  ScalarSignal (N.to_nat 476%N) 32 (* io_nextPrivilege_csr_mhpmevent_23 *);
  ScalarSignal (N.to_nat 477%N) 32 (* io_nextPrivilege_csr_mhpmevent_24 *);
  ScalarSignal (N.to_nat 478%N) 32 (* io_nextPrivilege_csr_mhpmevent_25 *);
  ScalarSignal (N.to_nat 479%N) 32 (* io_nextPrivilege_csr_mhpmevent_26 *);
  ScalarSignal (N.to_nat 480%N) 32 (* io_nextPrivilege_csr_mhpmevent_27 *);
  ScalarSignal (N.to_nat 481%N) 32 (* io_nextPrivilege_csr_mhpmevent_28 *);
  ScalarSignal (N.to_nat 482%N) 32 (* io_nextPrivilege_csr_mhpmeventh_0 *);
  ScalarSignal (N.to_nat 483%N) 32 (* io_nextPrivilege_csr_mhpmeventh_1 *);
  ScalarSignal (N.to_nat 484%N) 32 (* io_nextPrivilege_csr_mhpmeventh_2 *);
  ScalarSignal (N.to_nat 485%N) 32 (* io_nextPrivilege_csr_mhpmeventh_3 *);
  ScalarSignal (N.to_nat 486%N) 32 (* io_nextPrivilege_csr_mhpmeventh_4 *);
  ScalarSignal (N.to_nat 487%N) 32 (* io_nextPrivilege_csr_mhpmeventh_5 *);
  ScalarSignal (N.to_nat 488%N) 32 (* io_nextPrivilege_csr_mhpmeventh_6 *);
  ScalarSignal (N.to_nat 489%N) 32 (* io_nextPrivilege_csr_mhpmeventh_7 *);
  ScalarSignal (N.to_nat 490%N) 32 (* io_nextPrivilege_csr_mhpmeventh_8 *);
  ScalarSignal (N.to_nat 491%N) 32 (* io_nextPrivilege_csr_mhpmeventh_9 *);
  ScalarSignal (N.to_nat 492%N) 32 (* io_nextPrivilege_csr_mhpmeventh_10 *);
  ScalarSignal (N.to_nat 493%N) 32 (* io_nextPrivilege_csr_mhpmeventh_11 *);
  ScalarSignal (N.to_nat 494%N) 32 (* io_nextPrivilege_csr_mhpmeventh_12 *);
  ScalarSignal (N.to_nat 495%N) 32 (* io_nextPrivilege_csr_mhpmeventh_13 *);
  ScalarSignal (N.to_nat 496%N) 32 (* io_nextPrivilege_csr_mhpmeventh_14 *);
  ScalarSignal (N.to_nat 497%N) 32 (* io_nextPrivilege_csr_mhpmeventh_15 *);
  ScalarSignal (N.to_nat 498%N) 32 (* io_nextPrivilege_csr_mhpmeventh_16 *);
  ScalarSignal (N.to_nat 499%N) 32 (* io_nextPrivilege_csr_mhpmeventh_17 *);
  ScalarSignal (N.to_nat 500%N) 32 (* io_nextPrivilege_csr_mhpmeventh_18 *);
  ScalarSignal (N.to_nat 501%N) 32 (* io_nextPrivilege_csr_mhpmeventh_19 *);
  ScalarSignal (N.to_nat 502%N) 32 (* io_nextPrivilege_csr_mhpmeventh_20 *);
  ScalarSignal (N.to_nat 503%N) 32 (* io_nextPrivilege_csr_mhpmeventh_21 *);
  ScalarSignal (N.to_nat 504%N) 32 (* io_nextPrivilege_csr_mhpmeventh_22 *);
  ScalarSignal (N.to_nat 505%N) 32 (* io_nextPrivilege_csr_mhpmeventh_23 *);
  ScalarSignal (N.to_nat 506%N) 32 (* io_nextPrivilege_csr_mhpmeventh_24 *);
  ScalarSignal (N.to_nat 507%N) 32 (* io_nextPrivilege_csr_mhpmeventh_25 *);
  ScalarSignal (N.to_nat 508%N) 32 (* io_nextPrivilege_csr_mhpmeventh_26 *);
  ScalarSignal (N.to_nat 509%N) 32 (* io_nextPrivilege_csr_mhpmeventh_27 *);
  ScalarSignal (N.to_nat 510%N) 32 (* io_nextPrivilege_csr_mhpmeventh_28 *);
  ScalarSignal (N.to_nat 511%N) 32 (* io_nextPrivilege_csr_stvec *)
].

Definition input_signals_4 : list SignalShape := [
  ScalarSignal (N.to_nat 512%N) 32 (* io_nextPrivilege_csr_scounteren *);
  ScalarSignal (N.to_nat 513%N) 32 (* io_nextPrivilege_csr_senvcfg *);
  ScalarSignal (N.to_nat 514%N) 32 (* io_nextPrivilege_csr_scountinhibit *);
  ScalarSignal (N.to_nat 515%N) 32 (* io_nextPrivilege_csr_sscratch *);
  ScalarSignal (N.to_nat 516%N) 32 (* io_nextPrivilege_csr_sepc *);
  ScalarSignal (N.to_nat 517%N) 32 (* io_nextPrivilege_csr_scause *);
  ScalarSignal (N.to_nat 518%N) 32 (* io_nextPrivilege_csr_stval *);
  ScalarSignal (N.to_nat 519%N) 32 (* io_nextPrivilege_csr_satp *);
  ScalarSignal (N.to_nat 520%N) 32 (* io_nextPrivilege_csr_stimecmp *);
  ScalarSignal (N.to_nat 521%N) 32 (* io_nextPrivilege_csr_stimecmph *);
  ScalarSignal (N.to_nat 522%N) 1 (* io_interrupt *);
  ScalarSignal (N.to_nat 525%N) 16 (* io_fetch_0_data *);
  ScalarSignal (N.to_nat 526%N) 1 (* io_fetch_0_fault *);
  ScalarSignal (N.to_nat 529%N) 16 (* io_fetch_1_data *);
  ScalarSignal (N.to_nat 530%N) 1 (* io_fetch_1_fault *);
  ScalarSignal (N.to_nat 531%N) 33 (* __fv_specCore_div__T_661_zero_unknown *);
  ScalarSignal (N.to_nat 532%N) 32 (* __fv_specCore_div__T_679_zero_unknown *);
  ScalarSignal (N.to_nat 533%N) 32 (* __fv_specCore_rem__T_694_zero_unknown *);
  ScalarSignal (N.to_nat 534%N) 32 (* __fv_specCore_rem__T_710_zero_unknown *)
].

Definition input_signals : list SignalShape := List.concat [
  input_signals_0;
  input_signals_1;
  input_signals_2;
  input_signals_3;
  input_signals_4
].

Definition register_signals : list SignalShape := List.concat [

].

Definition settled_signals_0 : list SignalShape := [
  ScalarSignal 0%nat 1 (* clock *);
  ScalarSignal 1%nat 1 (* reset *);
  ScalarSignal 2%nat 1 (* io_mem_read_valid *);
  ScalarSignal 3%nat 32 (* io_mem_read_addr *);
  ScalarSignal 4%nat 6 (* io_mem_read_memWidth *);
  ScalarSignal 5%nat 32 (* io_mem_read_data *);
  ScalarSignal 6%nat 1 (* io_mem_write_valid *);
  ScalarSignal 7%nat 32 (* io_mem_write_addr *);
  ScalarSignal 8%nat 6 (* io_mem_write_memWidth *);
  ScalarSignal 9%nat 32 (* io_mem_write_data *);
  ScalarSignal 10%nat 12 (* io_irqLines *);
  ScalarSignal 11%nat 16 (* io_fence_order *);
  ScalarSignal 12%nat 1 (* io_fence_instruction *);
  ScalarSignal 13%nat 1 (* io_fence_translation *);
  ScalarSignal 14%nat 1 (* io_fence_allVA *);
  ScalarSignal 15%nat 1 (* io_fence_allASID *);
  ScalarSignal 16%nat 20 (* io_fence_vpn *);
  ScalarSignal 17%nat 9 (* io_fence_asid *);
  ScalarSignal 18%nat 1 (* io_tlb_0_valid *);
  ScalarSignal 19%nat 32 (* io_tlb_0_addr *);
  ScalarSignal 20%nat 32 (* io_tlb_0_data *);
  ScalarSignal 21%nat 1 (* io_tlb_1_valid *);
  ScalarSignal 22%nat 32 (* io_tlb_1_addr *);
  ScalarSignal 23%nat 32 (* io_tlb_1_data *);
  ScalarSignal 24%nat 1 (* io_tlb_2_valid *);
  ScalarSignal 25%nat 32 (* io_tlb_2_addr *);
  ScalarSignal 26%nat 32 (* io_tlb_2_data *);
  ScalarSignal 27%nat 1 (* io_tlb_3_valid *);
  ScalarSignal 28%nat 32 (* io_tlb_3_addr *);
  ScalarSignal 29%nat 32 (* io_tlb_3_data *);
  ScalarSignal 30%nat 1 (* io_tlb_4_valid *);
  ScalarSignal 31%nat 32 (* io_tlb_4_addr *);
  ScalarSignal 32%nat 32 (* io_tlb_4_data *);
  ScalarSignal 33%nat 1 (* io_tlb_5_valid *);
  ScalarSignal 34%nat 32 (* io_tlb_5_addr *);
  ScalarSignal 35%nat 32 (* io_tlb_5_data *);
  ScalarSignal 36%nat 1 (* io_fetchPA_valid *);
  ScalarSignal 37%nat 32 (* io_fetchPA_bits *);
  ScalarSignal 38%nat 1 (* io_instCommit_valid *);
  ScalarSignal 39%nat 1 (* io_instCommit_excp *);
  ScalarSignal 40%nat 32 (* io_instCommit_inst *);
  ScalarSignal 41%nat 32 (* io_instCommit_pc *);
  ScalarSignal 42%nat 32 (* io_instCommit_npc *);
  ScalarSignal 43%nat 5 (* io_writeback_rs1Addr *);
  ScalarSignal 44%nat 5 (* io_writeback_rs2Addr *);
  ScalarSignal 45%nat 32 (* io_writeback_rs1Data *);
  ScalarSignal 46%nat 32 (* io_writeback_rs2Data *);
  ScalarSignal 47%nat 1 (* io_writeback_rdWen *);
  ScalarSignal 48%nat 5 (* io_writeback_rdAddr *);
  ScalarSignal 49%nat 32 (* io_writeback_rdData *);
  ScalarSignal 50%nat 2 (* io_privilege_mode *);
  ScalarSignal 51%nat 32 (* io_privilege_csr_mvendorid *);
  ScalarSignal 52%nat 32 (* io_privilege_csr_marchid *);
  ScalarSignal 53%nat 32 (* io_privilege_csr_mimpid *);
  ScalarSignal 54%nat 32 (* io_privilege_csr_mhartid *);
  ScalarSignal 55%nat 32 (* io_privilege_csr_mconfigptr *);
  ScalarSignal 56%nat 32 (* io_privilege_csr_mstatus *);
  ScalarSignal 57%nat 32 (* io_privilege_csr_misa *);
  ScalarSignal 58%nat 32 (* io_privilege_csr_medeleg *);
  ScalarSignal 59%nat 32 (* io_privilege_csr_mideleg *);
  ScalarSignal 60%nat 32 (* io_privilege_csr_mie *);
  ScalarSignal 61%nat 32 (* io_privilege_csr_mtvec *);
  ScalarSignal 62%nat 32 (* io_privilege_csr_mcounteren *);
  ScalarSignal 63%nat 32 (* io_privilege_csr_mstatush *);
  ScalarSignal 64%nat 32 (* io_privilege_csr_medelegh *);
  ScalarSignal 65%nat 32 (* io_privilege_csr_mscratch *);
  ScalarSignal 66%nat 32 (* io_privilege_csr_mepc *);
  ScalarSignal 67%nat 32 (* io_privilege_csr_mcause *);
  ScalarSignal 68%nat 32 (* io_privilege_csr_mip *);
  ScalarSignal 69%nat 32 (* io_privilege_csr_mtval *);
  ScalarSignal 70%nat 32 (* io_privilege_csr_menvcfg *);
  ScalarSignal 71%nat 32 (* io_privilege_csr_menvcfgh *);
  ScalarSignal 72%nat 32 (* io_privilege_csr_mseccfg *);
  ScalarSignal 73%nat 32 (* io_privilege_csr_mseccfgh *);
  ScalarSignal 74%nat 32 (* io_privilege_csr_pmpcfg_0 *);
  ScalarSignal 75%nat 32 (* io_privilege_csr_pmpcfg_1 *);
  ScalarSignal 76%nat 32 (* io_privilege_csr_pmpcfg_2 *);
  ScalarSignal 77%nat 32 (* io_privilege_csr_pmpcfg_3 *);
  ScalarSignal 78%nat 32 (* io_privilege_csr_pmpcfg_4 *);
  ScalarSignal 79%nat 32 (* io_privilege_csr_pmpcfg_5 *);
  ScalarSignal 80%nat 32 (* io_privilege_csr_pmpcfg_6 *);
  ScalarSignal 81%nat 32 (* io_privilege_csr_pmpcfg_7 *);
  ScalarSignal 82%nat 32 (* io_privilege_csr_pmpcfg_8 *);
  ScalarSignal 83%nat 32 (* io_privilege_csr_pmpcfg_9 *);
  ScalarSignal 84%nat 32 (* io_privilege_csr_pmpcfg_10 *);
  ScalarSignal 85%nat 32 (* io_privilege_csr_pmpcfg_11 *);
  ScalarSignal 86%nat 32 (* io_privilege_csr_pmpcfg_12 *);
  ScalarSignal 87%nat 32 (* io_privilege_csr_pmpcfg_13 *);
  ScalarSignal 88%nat 32 (* io_privilege_csr_pmpcfg_14 *);
  ScalarSignal 89%nat 32 (* io_privilege_csr_pmpcfg_15 *);
  ScalarSignal 90%nat 32 (* io_privilege_csr_pmpaddr_0 *);
  ScalarSignal 91%nat 32 (* io_privilege_csr_pmpaddr_1 *);
  ScalarSignal 92%nat 32 (* io_privilege_csr_pmpaddr_2 *);
  ScalarSignal 93%nat 32 (* io_privilege_csr_pmpaddr_3 *);
  ScalarSignal 94%nat 32 (* io_privilege_csr_pmpaddr_4 *);
  ScalarSignal 95%nat 32 (* io_privilege_csr_pmpaddr_5 *);
  ScalarSignal 96%nat 32 (* io_privilege_csr_pmpaddr_6 *);
  ScalarSignal 97%nat 32 (* io_privilege_csr_pmpaddr_7 *);
  ScalarSignal 98%nat 32 (* io_privilege_csr_pmpaddr_8 *);
  ScalarSignal 99%nat 32 (* io_privilege_csr_pmpaddr_9 *);
  ScalarSignal (N.to_nat 100%N) 32 (* io_privilege_csr_pmpaddr_10 *);
  ScalarSignal (N.to_nat 101%N) 32 (* io_privilege_csr_pmpaddr_11 *);
  ScalarSignal (N.to_nat 102%N) 32 (* io_privilege_csr_pmpaddr_12 *);
  ScalarSignal (N.to_nat 103%N) 32 (* io_privilege_csr_pmpaddr_13 *);
  ScalarSignal (N.to_nat 104%N) 32 (* io_privilege_csr_pmpaddr_14 *);
  ScalarSignal (N.to_nat 105%N) 32 (* io_privilege_csr_pmpaddr_15 *);
  ScalarSignal (N.to_nat 106%N) 32 (* io_privilege_csr_pmpaddr_16 *);
  ScalarSignal (N.to_nat 107%N) 32 (* io_privilege_csr_pmpaddr_17 *);
  ScalarSignal (N.to_nat 108%N) 32 (* io_privilege_csr_pmpaddr_18 *);
  ScalarSignal (N.to_nat 109%N) 32 (* io_privilege_csr_pmpaddr_19 *);
  ScalarSignal (N.to_nat 110%N) 32 (* io_privilege_csr_pmpaddr_20 *);
  ScalarSignal (N.to_nat 111%N) 32 (* io_privilege_csr_pmpaddr_21 *);
  ScalarSignal (N.to_nat 112%N) 32 (* io_privilege_csr_pmpaddr_22 *);
  ScalarSignal (N.to_nat 113%N) 32 (* io_privilege_csr_pmpaddr_23 *);
  ScalarSignal (N.to_nat 114%N) 32 (* io_privilege_csr_pmpaddr_24 *);
  ScalarSignal (N.to_nat 115%N) 32 (* io_privilege_csr_pmpaddr_25 *);
  ScalarSignal (N.to_nat 116%N) 32 (* io_privilege_csr_pmpaddr_26 *);
  ScalarSignal (N.to_nat 117%N) 32 (* io_privilege_csr_pmpaddr_27 *);
  ScalarSignal (N.to_nat 118%N) 32 (* io_privilege_csr_pmpaddr_28 *);
  ScalarSignal (N.to_nat 119%N) 32 (* io_privilege_csr_pmpaddr_29 *);
  ScalarSignal (N.to_nat 120%N) 32 (* io_privilege_csr_pmpaddr_30 *);
  ScalarSignal (N.to_nat 121%N) 32 (* io_privilege_csr_pmpaddr_31 *);
  ScalarSignal (N.to_nat 122%N) 32 (* io_privilege_csr_pmpaddr_32 *);
  ScalarSignal (N.to_nat 123%N) 32 (* io_privilege_csr_pmpaddr_33 *);
  ScalarSignal (N.to_nat 124%N) 32 (* io_privilege_csr_pmpaddr_34 *);
  ScalarSignal (N.to_nat 125%N) 32 (* io_privilege_csr_pmpaddr_35 *);
  ScalarSignal (N.to_nat 126%N) 32 (* io_privilege_csr_pmpaddr_36 *);
  ScalarSignal (N.to_nat 127%N) 32 (* io_privilege_csr_pmpaddr_37 *)
].

Definition settled_signals_1 : list SignalShape := [
  ScalarSignal (N.to_nat 128%N) 32 (* io_privilege_csr_pmpaddr_38 *);
  ScalarSignal (N.to_nat 129%N) 32 (* io_privilege_csr_pmpaddr_39 *);
  ScalarSignal (N.to_nat 130%N) 32 (* io_privilege_csr_pmpaddr_40 *);
  ScalarSignal (N.to_nat 131%N) 32 (* io_privilege_csr_pmpaddr_41 *);
  ScalarSignal (N.to_nat 132%N) 32 (* io_privilege_csr_pmpaddr_42 *);
  ScalarSignal (N.to_nat 133%N) 32 (* io_privilege_csr_pmpaddr_43 *);
  ScalarSignal (N.to_nat 134%N) 32 (* io_privilege_csr_pmpaddr_44 *);
  ScalarSignal (N.to_nat 135%N) 32 (* io_privilege_csr_pmpaddr_45 *);
  ScalarSignal (N.to_nat 136%N) 32 (* io_privilege_csr_pmpaddr_46 *);
  ScalarSignal (N.to_nat 137%N) 32 (* io_privilege_csr_pmpaddr_47 *);
  ScalarSignal (N.to_nat 138%N) 32 (* io_privilege_csr_pmpaddr_48 *);
  ScalarSignal (N.to_nat 139%N) 32 (* io_privilege_csr_pmpaddr_49 *);
  ScalarSignal (N.to_nat 140%N) 32 (* io_privilege_csr_pmpaddr_50 *);
  ScalarSignal (N.to_nat 141%N) 32 (* io_privilege_csr_pmpaddr_51 *);
  ScalarSignal (N.to_nat 142%N) 32 (* io_privilege_csr_pmpaddr_52 *);
  ScalarSignal (N.to_nat 143%N) 32 (* io_privilege_csr_pmpaddr_53 *);
  ScalarSignal (N.to_nat 144%N) 32 (* io_privilege_csr_pmpaddr_54 *);
  ScalarSignal (N.to_nat 145%N) 32 (* io_privilege_csr_pmpaddr_55 *);
  ScalarSignal (N.to_nat 146%N) 32 (* io_privilege_csr_pmpaddr_56 *);
  ScalarSignal (N.to_nat 147%N) 32 (* io_privilege_csr_pmpaddr_57 *);
  ScalarSignal (N.to_nat 148%N) 32 (* io_privilege_csr_pmpaddr_58 *);
  ScalarSignal (N.to_nat 149%N) 32 (* io_privilege_csr_pmpaddr_59 *);
  ScalarSignal (N.to_nat 150%N) 32 (* io_privilege_csr_pmpaddr_60 *);
  ScalarSignal (N.to_nat 151%N) 32 (* io_privilege_csr_pmpaddr_61 *);
  ScalarSignal (N.to_nat 152%N) 32 (* io_privilege_csr_pmpaddr_62 *);
  ScalarSignal (N.to_nat 153%N) 32 (* io_privilege_csr_pmpaddr_63 *);
  ScalarSignal (N.to_nat 154%N) 32 (* io_privilege_csr_mcycle *);
  ScalarSignal (N.to_nat 155%N) 32 (* io_privilege_csr_minstret *);
  ScalarSignal (N.to_nat 156%N) 32 (* io_privilege_csr_mhpmcounter_0 *);
  ScalarSignal (N.to_nat 157%N) 32 (* io_privilege_csr_mhpmcounter_1 *);
  ScalarSignal (N.to_nat 158%N) 32 (* io_privilege_csr_mhpmcounter_2 *);
  ScalarSignal (N.to_nat 159%N) 32 (* io_privilege_csr_mhpmcounter_3 *);
  ScalarSignal (N.to_nat 160%N) 32 (* io_privilege_csr_mhpmcounter_4 *);
  ScalarSignal (N.to_nat 161%N) 32 (* io_privilege_csr_mhpmcounter_5 *);
  ScalarSignal (N.to_nat 162%N) 32 (* io_privilege_csr_mhpmcounter_6 *);
  ScalarSignal (N.to_nat 163%N) 32 (* io_privilege_csr_mhpmcounter_7 *);
  ScalarSignal (N.to_nat 164%N) 32 (* io_privilege_csr_mhpmcounter_8 *);
  ScalarSignal (N.to_nat 165%N) 32 (* io_privilege_csr_mhpmcounter_9 *);
  ScalarSignal (N.to_nat 166%N) 32 (* io_privilege_csr_mhpmcounter_10 *);
  ScalarSignal (N.to_nat 167%N) 32 (* io_privilege_csr_mhpmcounter_11 *);
  ScalarSignal (N.to_nat 168%N) 32 (* io_privilege_csr_mhpmcounter_12 *);
  ScalarSignal (N.to_nat 169%N) 32 (* io_privilege_csr_mhpmcounter_13 *);
  ScalarSignal (N.to_nat 170%N) 32 (* io_privilege_csr_mhpmcounter_14 *);
  ScalarSignal (N.to_nat 171%N) 32 (* io_privilege_csr_mhpmcounter_15 *);
  ScalarSignal (N.to_nat 172%N) 32 (* io_privilege_csr_mhpmcounter_16 *);
  ScalarSignal (N.to_nat 173%N) 32 (* io_privilege_csr_mhpmcounter_17 *);
  ScalarSignal (N.to_nat 174%N) 32 (* io_privilege_csr_mhpmcounter_18 *);
  ScalarSignal (N.to_nat 175%N) 32 (* io_privilege_csr_mhpmcounter_19 *);
  ScalarSignal (N.to_nat 176%N) 32 (* io_privilege_csr_mhpmcounter_20 *);
  ScalarSignal (N.to_nat 177%N) 32 (* io_privilege_csr_mhpmcounter_21 *);
  ScalarSignal (N.to_nat 178%N) 32 (* io_privilege_csr_mhpmcounter_22 *);
  ScalarSignal (N.to_nat 179%N) 32 (* io_privilege_csr_mhpmcounter_23 *);
  ScalarSignal (N.to_nat 180%N) 32 (* io_privilege_csr_mhpmcounter_24 *);
  ScalarSignal (N.to_nat 181%N) 32 (* io_privilege_csr_mhpmcounter_25 *);
  ScalarSignal (N.to_nat 182%N) 32 (* io_privilege_csr_mhpmcounter_26 *);
  ScalarSignal (N.to_nat 183%N) 32 (* io_privilege_csr_mhpmcounter_27 *);
  ScalarSignal (N.to_nat 184%N) 32 (* io_privilege_csr_mhpmcounter_28 *);
  ScalarSignal (N.to_nat 185%N) 32 (* io_privilege_csr_mcycleh *);
  ScalarSignal (N.to_nat 186%N) 32 (* io_privilege_csr_minstreth *);
  ScalarSignal (N.to_nat 187%N) 32 (* io_privilege_csr_mhpmcounterh_0 *);
  ScalarSignal (N.to_nat 188%N) 32 (* io_privilege_csr_mhpmcounterh_1 *);
  ScalarSignal (N.to_nat 189%N) 32 (* io_privilege_csr_mhpmcounterh_2 *);
  ScalarSignal (N.to_nat 190%N) 32 (* io_privilege_csr_mhpmcounterh_3 *);
  ScalarSignal (N.to_nat 191%N) 32 (* io_privilege_csr_mhpmcounterh_4 *);
  ScalarSignal (N.to_nat 192%N) 32 (* io_privilege_csr_mhpmcounterh_5 *);
  ScalarSignal (N.to_nat 193%N) 32 (* io_privilege_csr_mhpmcounterh_6 *);
  ScalarSignal (N.to_nat 194%N) 32 (* io_privilege_csr_mhpmcounterh_7 *);
  ScalarSignal (N.to_nat 195%N) 32 (* io_privilege_csr_mhpmcounterh_8 *);
  ScalarSignal (N.to_nat 196%N) 32 (* io_privilege_csr_mhpmcounterh_9 *);
  ScalarSignal (N.to_nat 197%N) 32 (* io_privilege_csr_mhpmcounterh_10 *);
  ScalarSignal (N.to_nat 198%N) 32 (* io_privilege_csr_mhpmcounterh_11 *);
  ScalarSignal (N.to_nat 199%N) 32 (* io_privilege_csr_mhpmcounterh_12 *);
  ScalarSignal (N.to_nat 200%N) 32 (* io_privilege_csr_mhpmcounterh_13 *);
  ScalarSignal (N.to_nat 201%N) 32 (* io_privilege_csr_mhpmcounterh_14 *);
  ScalarSignal (N.to_nat 202%N) 32 (* io_privilege_csr_mhpmcounterh_15 *);
  ScalarSignal (N.to_nat 203%N) 32 (* io_privilege_csr_mhpmcounterh_16 *);
  ScalarSignal (N.to_nat 204%N) 32 (* io_privilege_csr_mhpmcounterh_17 *);
  ScalarSignal (N.to_nat 205%N) 32 (* io_privilege_csr_mhpmcounterh_18 *);
  ScalarSignal (N.to_nat 206%N) 32 (* io_privilege_csr_mhpmcounterh_19 *);
  ScalarSignal (N.to_nat 207%N) 32 (* io_privilege_csr_mhpmcounterh_20 *);
  ScalarSignal (N.to_nat 208%N) 32 (* io_privilege_csr_mhpmcounterh_21 *);
  ScalarSignal (N.to_nat 209%N) 32 (* io_privilege_csr_mhpmcounterh_22 *);
  ScalarSignal (N.to_nat 210%N) 32 (* io_privilege_csr_mhpmcounterh_23 *);
  ScalarSignal (N.to_nat 211%N) 32 (* io_privilege_csr_mhpmcounterh_24 *);
  ScalarSignal (N.to_nat 212%N) 32 (* io_privilege_csr_mhpmcounterh_25 *);
  ScalarSignal (N.to_nat 213%N) 32 (* io_privilege_csr_mhpmcounterh_26 *);
  ScalarSignal (N.to_nat 214%N) 32 (* io_privilege_csr_mhpmcounterh_27 *);
  ScalarSignal (N.to_nat 215%N) 32 (* io_privilege_csr_mhpmcounterh_28 *);
  ScalarSignal (N.to_nat 216%N) 32 (* io_privilege_csr_mcountinhibit *);
  ScalarSignal (N.to_nat 217%N) 32 (* io_privilege_csr_mhpmevent_0 *);
  ScalarSignal (N.to_nat 218%N) 32 (* io_privilege_csr_mhpmevent_1 *);
  ScalarSignal (N.to_nat 219%N) 32 (* io_privilege_csr_mhpmevent_2 *);
  ScalarSignal (N.to_nat 220%N) 32 (* io_privilege_csr_mhpmevent_3 *);
  ScalarSignal (N.to_nat 221%N) 32 (* io_privilege_csr_mhpmevent_4 *);
  ScalarSignal (N.to_nat 222%N) 32 (* io_privilege_csr_mhpmevent_5 *);
  ScalarSignal (N.to_nat 223%N) 32 (* io_privilege_csr_mhpmevent_6 *);
  ScalarSignal (N.to_nat 224%N) 32 (* io_privilege_csr_mhpmevent_7 *);
  ScalarSignal (N.to_nat 225%N) 32 (* io_privilege_csr_mhpmevent_8 *);
  ScalarSignal (N.to_nat 226%N) 32 (* io_privilege_csr_mhpmevent_9 *);
  ScalarSignal (N.to_nat 227%N) 32 (* io_privilege_csr_mhpmevent_10 *);
  ScalarSignal (N.to_nat 228%N) 32 (* io_privilege_csr_mhpmevent_11 *);
  ScalarSignal (N.to_nat 229%N) 32 (* io_privilege_csr_mhpmevent_12 *);
  ScalarSignal (N.to_nat 230%N) 32 (* io_privilege_csr_mhpmevent_13 *);
  ScalarSignal (N.to_nat 231%N) 32 (* io_privilege_csr_mhpmevent_14 *);
  ScalarSignal (N.to_nat 232%N) 32 (* io_privilege_csr_mhpmevent_15 *);
  ScalarSignal (N.to_nat 233%N) 32 (* io_privilege_csr_mhpmevent_16 *);
  ScalarSignal (N.to_nat 234%N) 32 (* io_privilege_csr_mhpmevent_17 *);
  ScalarSignal (N.to_nat 235%N) 32 (* io_privilege_csr_mhpmevent_18 *);
  ScalarSignal (N.to_nat 236%N) 32 (* io_privilege_csr_mhpmevent_19 *);
  ScalarSignal (N.to_nat 237%N) 32 (* io_privilege_csr_mhpmevent_20 *);
  ScalarSignal (N.to_nat 238%N) 32 (* io_privilege_csr_mhpmevent_21 *);
  ScalarSignal (N.to_nat 239%N) 32 (* io_privilege_csr_mhpmevent_22 *);
  ScalarSignal (N.to_nat 240%N) 32 (* io_privilege_csr_mhpmevent_23 *);
  ScalarSignal (N.to_nat 241%N) 32 (* io_privilege_csr_mhpmevent_24 *);
  ScalarSignal (N.to_nat 242%N) 32 (* io_privilege_csr_mhpmevent_25 *);
  ScalarSignal (N.to_nat 243%N) 32 (* io_privilege_csr_mhpmevent_26 *);
  ScalarSignal (N.to_nat 244%N) 32 (* io_privilege_csr_mhpmevent_27 *);
  ScalarSignal (N.to_nat 245%N) 32 (* io_privilege_csr_mhpmevent_28 *);
  ScalarSignal (N.to_nat 246%N) 32 (* io_privilege_csr_mhpmeventh_0 *);
  ScalarSignal (N.to_nat 247%N) 32 (* io_privilege_csr_mhpmeventh_1 *);
  ScalarSignal (N.to_nat 248%N) 32 (* io_privilege_csr_mhpmeventh_2 *);
  ScalarSignal (N.to_nat 249%N) 32 (* io_privilege_csr_mhpmeventh_3 *);
  ScalarSignal (N.to_nat 250%N) 32 (* io_privilege_csr_mhpmeventh_4 *);
  ScalarSignal (N.to_nat 251%N) 32 (* io_privilege_csr_mhpmeventh_5 *);
  ScalarSignal (N.to_nat 252%N) 32 (* io_privilege_csr_mhpmeventh_6 *);
  ScalarSignal (N.to_nat 253%N) 32 (* io_privilege_csr_mhpmeventh_7 *);
  ScalarSignal (N.to_nat 254%N) 32 (* io_privilege_csr_mhpmeventh_8 *);
  ScalarSignal (N.to_nat 255%N) 32 (* io_privilege_csr_mhpmeventh_9 *)
].

Definition settled_signals_2 : list SignalShape := [
  ScalarSignal (N.to_nat 256%N) 32 (* io_privilege_csr_mhpmeventh_10 *);
  ScalarSignal (N.to_nat 257%N) 32 (* io_privilege_csr_mhpmeventh_11 *);
  ScalarSignal (N.to_nat 258%N) 32 (* io_privilege_csr_mhpmeventh_12 *);
  ScalarSignal (N.to_nat 259%N) 32 (* io_privilege_csr_mhpmeventh_13 *);
  ScalarSignal (N.to_nat 260%N) 32 (* io_privilege_csr_mhpmeventh_14 *);
  ScalarSignal (N.to_nat 261%N) 32 (* io_privilege_csr_mhpmeventh_15 *);
  ScalarSignal (N.to_nat 262%N) 32 (* io_privilege_csr_mhpmeventh_16 *);
  ScalarSignal (N.to_nat 263%N) 32 (* io_privilege_csr_mhpmeventh_17 *);
  ScalarSignal (N.to_nat 264%N) 32 (* io_privilege_csr_mhpmeventh_18 *);
  ScalarSignal (N.to_nat 265%N) 32 (* io_privilege_csr_mhpmeventh_19 *);
  ScalarSignal (N.to_nat 266%N) 32 (* io_privilege_csr_mhpmeventh_20 *);
  ScalarSignal (N.to_nat 267%N) 32 (* io_privilege_csr_mhpmeventh_21 *);
  ScalarSignal (N.to_nat 268%N) 32 (* io_privilege_csr_mhpmeventh_22 *);
  ScalarSignal (N.to_nat 269%N) 32 (* io_privilege_csr_mhpmeventh_23 *);
  ScalarSignal (N.to_nat 270%N) 32 (* io_privilege_csr_mhpmeventh_24 *);
  ScalarSignal (N.to_nat 271%N) 32 (* io_privilege_csr_mhpmeventh_25 *);
  ScalarSignal (N.to_nat 272%N) 32 (* io_privilege_csr_mhpmeventh_26 *);
  ScalarSignal (N.to_nat 273%N) 32 (* io_privilege_csr_mhpmeventh_27 *);
  ScalarSignal (N.to_nat 274%N) 32 (* io_privilege_csr_mhpmeventh_28 *);
  ScalarSignal (N.to_nat 275%N) 32 (* io_privilege_csr_stvec *);
  ScalarSignal (N.to_nat 276%N) 32 (* io_privilege_csr_scounteren *);
  ScalarSignal (N.to_nat 277%N) 32 (* io_privilege_csr_senvcfg *);
  ScalarSignal (N.to_nat 278%N) 32 (* io_privilege_csr_scountinhibit *);
  ScalarSignal (N.to_nat 279%N) 32 (* io_privilege_csr_sscratch *);
  ScalarSignal (N.to_nat 280%N) 32 (* io_privilege_csr_sepc *);
  ScalarSignal (N.to_nat 281%N) 32 (* io_privilege_csr_scause *);
  ScalarSignal (N.to_nat 282%N) 32 (* io_privilege_csr_stval *);
  ScalarSignal (N.to_nat 283%N) 32 (* io_privilege_csr_satp *);
  ScalarSignal (N.to_nat 284%N) 32 (* io_privilege_csr_stimecmp *);
  ScalarSignal (N.to_nat 285%N) 32 (* io_privilege_csr_stimecmph *);
  ScalarSignal (N.to_nat 286%N) 2 (* io_nextPrivilege_mode *);
  ScalarSignal (N.to_nat 287%N) 32 (* io_nextPrivilege_csr_mvendorid *);
  ScalarSignal (N.to_nat 288%N) 32 (* io_nextPrivilege_csr_marchid *);
  ScalarSignal (N.to_nat 289%N) 32 (* io_nextPrivilege_csr_mimpid *);
  ScalarSignal (N.to_nat 290%N) 32 (* io_nextPrivilege_csr_mhartid *);
  ScalarSignal (N.to_nat 291%N) 32 (* io_nextPrivilege_csr_mconfigptr *);
  ScalarSignal (N.to_nat 292%N) 32 (* io_nextPrivilege_csr_mstatus *);
  ScalarSignal (N.to_nat 293%N) 32 (* io_nextPrivilege_csr_misa *);
  ScalarSignal (N.to_nat 294%N) 32 (* io_nextPrivilege_csr_medeleg *);
  ScalarSignal (N.to_nat 295%N) 32 (* io_nextPrivilege_csr_mideleg *);
  ScalarSignal (N.to_nat 296%N) 32 (* io_nextPrivilege_csr_mie *);
  ScalarSignal (N.to_nat 297%N) 32 (* io_nextPrivilege_csr_mtvec *);
  ScalarSignal (N.to_nat 298%N) 32 (* io_nextPrivilege_csr_mcounteren *);
  ScalarSignal (N.to_nat 299%N) 32 (* io_nextPrivilege_csr_mstatush *);
  ScalarSignal (N.to_nat 300%N) 32 (* io_nextPrivilege_csr_medelegh *);
  ScalarSignal (N.to_nat 301%N) 32 (* io_nextPrivilege_csr_mscratch *);
  ScalarSignal (N.to_nat 302%N) 32 (* io_nextPrivilege_csr_mepc *);
  ScalarSignal (N.to_nat 303%N) 32 (* io_nextPrivilege_csr_mcause *);
  ScalarSignal (N.to_nat 304%N) 32 (* io_nextPrivilege_csr_mip *);
  ScalarSignal (N.to_nat 305%N) 32 (* io_nextPrivilege_csr_mtval *);
  ScalarSignal (N.to_nat 306%N) 32 (* io_nextPrivilege_csr_menvcfg *);
  ScalarSignal (N.to_nat 307%N) 32 (* io_nextPrivilege_csr_menvcfgh *);
  ScalarSignal (N.to_nat 308%N) 32 (* io_nextPrivilege_csr_mseccfg *);
  ScalarSignal (N.to_nat 309%N) 32 (* io_nextPrivilege_csr_mseccfgh *);
  ScalarSignal (N.to_nat 310%N) 32 (* io_nextPrivilege_csr_pmpcfg_0 *);
  ScalarSignal (N.to_nat 311%N) 32 (* io_nextPrivilege_csr_pmpcfg_1 *);
  ScalarSignal (N.to_nat 312%N) 32 (* io_nextPrivilege_csr_pmpcfg_2 *);
  ScalarSignal (N.to_nat 313%N) 32 (* io_nextPrivilege_csr_pmpcfg_3 *);
  ScalarSignal (N.to_nat 314%N) 32 (* io_nextPrivilege_csr_pmpcfg_4 *);
  ScalarSignal (N.to_nat 315%N) 32 (* io_nextPrivilege_csr_pmpcfg_5 *);
  ScalarSignal (N.to_nat 316%N) 32 (* io_nextPrivilege_csr_pmpcfg_6 *);
  ScalarSignal (N.to_nat 317%N) 32 (* io_nextPrivilege_csr_pmpcfg_7 *);
  ScalarSignal (N.to_nat 318%N) 32 (* io_nextPrivilege_csr_pmpcfg_8 *);
  ScalarSignal (N.to_nat 319%N) 32 (* io_nextPrivilege_csr_pmpcfg_9 *);
  ScalarSignal (N.to_nat 320%N) 32 (* io_nextPrivilege_csr_pmpcfg_10 *);
  ScalarSignal (N.to_nat 321%N) 32 (* io_nextPrivilege_csr_pmpcfg_11 *);
  ScalarSignal (N.to_nat 322%N) 32 (* io_nextPrivilege_csr_pmpcfg_12 *);
  ScalarSignal (N.to_nat 323%N) 32 (* io_nextPrivilege_csr_pmpcfg_13 *);
  ScalarSignal (N.to_nat 324%N) 32 (* io_nextPrivilege_csr_pmpcfg_14 *);
  ScalarSignal (N.to_nat 325%N) 32 (* io_nextPrivilege_csr_pmpcfg_15 *);
  ScalarSignal (N.to_nat 326%N) 32 (* io_nextPrivilege_csr_pmpaddr_0 *);
  ScalarSignal (N.to_nat 327%N) 32 (* io_nextPrivilege_csr_pmpaddr_1 *);
  ScalarSignal (N.to_nat 328%N) 32 (* io_nextPrivilege_csr_pmpaddr_2 *);
  ScalarSignal (N.to_nat 329%N) 32 (* io_nextPrivilege_csr_pmpaddr_3 *);
  ScalarSignal (N.to_nat 330%N) 32 (* io_nextPrivilege_csr_pmpaddr_4 *);
  ScalarSignal (N.to_nat 331%N) 32 (* io_nextPrivilege_csr_pmpaddr_5 *);
  ScalarSignal (N.to_nat 332%N) 32 (* io_nextPrivilege_csr_pmpaddr_6 *);
  ScalarSignal (N.to_nat 333%N) 32 (* io_nextPrivilege_csr_pmpaddr_7 *);
  ScalarSignal (N.to_nat 334%N) 32 (* io_nextPrivilege_csr_pmpaddr_8 *);
  ScalarSignal (N.to_nat 335%N) 32 (* io_nextPrivilege_csr_pmpaddr_9 *);
  ScalarSignal (N.to_nat 336%N) 32 (* io_nextPrivilege_csr_pmpaddr_10 *);
  ScalarSignal (N.to_nat 337%N) 32 (* io_nextPrivilege_csr_pmpaddr_11 *);
  ScalarSignal (N.to_nat 338%N) 32 (* io_nextPrivilege_csr_pmpaddr_12 *);
  ScalarSignal (N.to_nat 339%N) 32 (* io_nextPrivilege_csr_pmpaddr_13 *);
  ScalarSignal (N.to_nat 340%N) 32 (* io_nextPrivilege_csr_pmpaddr_14 *);
  ScalarSignal (N.to_nat 341%N) 32 (* io_nextPrivilege_csr_pmpaddr_15 *);
  ScalarSignal (N.to_nat 342%N) 32 (* io_nextPrivilege_csr_pmpaddr_16 *);
  ScalarSignal (N.to_nat 343%N) 32 (* io_nextPrivilege_csr_pmpaddr_17 *);
  ScalarSignal (N.to_nat 344%N) 32 (* io_nextPrivilege_csr_pmpaddr_18 *);
  ScalarSignal (N.to_nat 345%N) 32 (* io_nextPrivilege_csr_pmpaddr_19 *);
  ScalarSignal (N.to_nat 346%N) 32 (* io_nextPrivilege_csr_pmpaddr_20 *);
  ScalarSignal (N.to_nat 347%N) 32 (* io_nextPrivilege_csr_pmpaddr_21 *);
  ScalarSignal (N.to_nat 348%N) 32 (* io_nextPrivilege_csr_pmpaddr_22 *);
  ScalarSignal (N.to_nat 349%N) 32 (* io_nextPrivilege_csr_pmpaddr_23 *);
  ScalarSignal (N.to_nat 350%N) 32 (* io_nextPrivilege_csr_pmpaddr_24 *);
  ScalarSignal (N.to_nat 351%N) 32 (* io_nextPrivilege_csr_pmpaddr_25 *);
  ScalarSignal (N.to_nat 352%N) 32 (* io_nextPrivilege_csr_pmpaddr_26 *);
  ScalarSignal (N.to_nat 353%N) 32 (* io_nextPrivilege_csr_pmpaddr_27 *);
  ScalarSignal (N.to_nat 354%N) 32 (* io_nextPrivilege_csr_pmpaddr_28 *);
  ScalarSignal (N.to_nat 355%N) 32 (* io_nextPrivilege_csr_pmpaddr_29 *);
  ScalarSignal (N.to_nat 356%N) 32 (* io_nextPrivilege_csr_pmpaddr_30 *);
  ScalarSignal (N.to_nat 357%N) 32 (* io_nextPrivilege_csr_pmpaddr_31 *);
  ScalarSignal (N.to_nat 358%N) 32 (* io_nextPrivilege_csr_pmpaddr_32 *);
  ScalarSignal (N.to_nat 359%N) 32 (* io_nextPrivilege_csr_pmpaddr_33 *);
  ScalarSignal (N.to_nat 360%N) 32 (* io_nextPrivilege_csr_pmpaddr_34 *);
  ScalarSignal (N.to_nat 361%N) 32 (* io_nextPrivilege_csr_pmpaddr_35 *);
  ScalarSignal (N.to_nat 362%N) 32 (* io_nextPrivilege_csr_pmpaddr_36 *);
  ScalarSignal (N.to_nat 363%N) 32 (* io_nextPrivilege_csr_pmpaddr_37 *);
  ScalarSignal (N.to_nat 364%N) 32 (* io_nextPrivilege_csr_pmpaddr_38 *);
  ScalarSignal (N.to_nat 365%N) 32 (* io_nextPrivilege_csr_pmpaddr_39 *);
  ScalarSignal (N.to_nat 366%N) 32 (* io_nextPrivilege_csr_pmpaddr_40 *);
  ScalarSignal (N.to_nat 367%N) 32 (* io_nextPrivilege_csr_pmpaddr_41 *);
  ScalarSignal (N.to_nat 368%N) 32 (* io_nextPrivilege_csr_pmpaddr_42 *);
  ScalarSignal (N.to_nat 369%N) 32 (* io_nextPrivilege_csr_pmpaddr_43 *);
  ScalarSignal (N.to_nat 370%N) 32 (* io_nextPrivilege_csr_pmpaddr_44 *);
  ScalarSignal (N.to_nat 371%N) 32 (* io_nextPrivilege_csr_pmpaddr_45 *);
  ScalarSignal (N.to_nat 372%N) 32 (* io_nextPrivilege_csr_pmpaddr_46 *);
  ScalarSignal (N.to_nat 373%N) 32 (* io_nextPrivilege_csr_pmpaddr_47 *);
  ScalarSignal (N.to_nat 374%N) 32 (* io_nextPrivilege_csr_pmpaddr_48 *);
  ScalarSignal (N.to_nat 375%N) 32 (* io_nextPrivilege_csr_pmpaddr_49 *);
  ScalarSignal (N.to_nat 376%N) 32 (* io_nextPrivilege_csr_pmpaddr_50 *);
  ScalarSignal (N.to_nat 377%N) 32 (* io_nextPrivilege_csr_pmpaddr_51 *);
  ScalarSignal (N.to_nat 378%N) 32 (* io_nextPrivilege_csr_pmpaddr_52 *);
  ScalarSignal (N.to_nat 379%N) 32 (* io_nextPrivilege_csr_pmpaddr_53 *);
  ScalarSignal (N.to_nat 380%N) 32 (* io_nextPrivilege_csr_pmpaddr_54 *);
  ScalarSignal (N.to_nat 381%N) 32 (* io_nextPrivilege_csr_pmpaddr_55 *);
  ScalarSignal (N.to_nat 382%N) 32 (* io_nextPrivilege_csr_pmpaddr_56 *);
  ScalarSignal (N.to_nat 383%N) 32 (* io_nextPrivilege_csr_pmpaddr_57 *)
].

Definition settled_signals_3 : list SignalShape := [
  ScalarSignal (N.to_nat 384%N) 32 (* io_nextPrivilege_csr_pmpaddr_58 *);
  ScalarSignal (N.to_nat 385%N) 32 (* io_nextPrivilege_csr_pmpaddr_59 *);
  ScalarSignal (N.to_nat 386%N) 32 (* io_nextPrivilege_csr_pmpaddr_60 *);
  ScalarSignal (N.to_nat 387%N) 32 (* io_nextPrivilege_csr_pmpaddr_61 *);
  ScalarSignal (N.to_nat 388%N) 32 (* io_nextPrivilege_csr_pmpaddr_62 *);
  ScalarSignal (N.to_nat 389%N) 32 (* io_nextPrivilege_csr_pmpaddr_63 *);
  ScalarSignal (N.to_nat 390%N) 32 (* io_nextPrivilege_csr_mcycle *);
  ScalarSignal (N.to_nat 391%N) 32 (* io_nextPrivilege_csr_minstret *);
  ScalarSignal (N.to_nat 392%N) 32 (* io_nextPrivilege_csr_mhpmcounter_0 *);
  ScalarSignal (N.to_nat 393%N) 32 (* io_nextPrivilege_csr_mhpmcounter_1 *);
  ScalarSignal (N.to_nat 394%N) 32 (* io_nextPrivilege_csr_mhpmcounter_2 *);
  ScalarSignal (N.to_nat 395%N) 32 (* io_nextPrivilege_csr_mhpmcounter_3 *);
  ScalarSignal (N.to_nat 396%N) 32 (* io_nextPrivilege_csr_mhpmcounter_4 *);
  ScalarSignal (N.to_nat 397%N) 32 (* io_nextPrivilege_csr_mhpmcounter_5 *);
  ScalarSignal (N.to_nat 398%N) 32 (* io_nextPrivilege_csr_mhpmcounter_6 *);
  ScalarSignal (N.to_nat 399%N) 32 (* io_nextPrivilege_csr_mhpmcounter_7 *);
  ScalarSignal (N.to_nat 400%N) 32 (* io_nextPrivilege_csr_mhpmcounter_8 *);
  ScalarSignal (N.to_nat 401%N) 32 (* io_nextPrivilege_csr_mhpmcounter_9 *);
  ScalarSignal (N.to_nat 402%N) 32 (* io_nextPrivilege_csr_mhpmcounter_10 *);
  ScalarSignal (N.to_nat 403%N) 32 (* io_nextPrivilege_csr_mhpmcounter_11 *);
  ScalarSignal (N.to_nat 404%N) 32 (* io_nextPrivilege_csr_mhpmcounter_12 *);
  ScalarSignal (N.to_nat 405%N) 32 (* io_nextPrivilege_csr_mhpmcounter_13 *);
  ScalarSignal (N.to_nat 406%N) 32 (* io_nextPrivilege_csr_mhpmcounter_14 *);
  ScalarSignal (N.to_nat 407%N) 32 (* io_nextPrivilege_csr_mhpmcounter_15 *);
  ScalarSignal (N.to_nat 408%N) 32 (* io_nextPrivilege_csr_mhpmcounter_16 *);
  ScalarSignal (N.to_nat 409%N) 32 (* io_nextPrivilege_csr_mhpmcounter_17 *);
  ScalarSignal (N.to_nat 410%N) 32 (* io_nextPrivilege_csr_mhpmcounter_18 *);
  ScalarSignal (N.to_nat 411%N) 32 (* io_nextPrivilege_csr_mhpmcounter_19 *);
  ScalarSignal (N.to_nat 412%N) 32 (* io_nextPrivilege_csr_mhpmcounter_20 *);
  ScalarSignal (N.to_nat 413%N) 32 (* io_nextPrivilege_csr_mhpmcounter_21 *);
  ScalarSignal (N.to_nat 414%N) 32 (* io_nextPrivilege_csr_mhpmcounter_22 *);
  ScalarSignal (N.to_nat 415%N) 32 (* io_nextPrivilege_csr_mhpmcounter_23 *);
  ScalarSignal (N.to_nat 416%N) 32 (* io_nextPrivilege_csr_mhpmcounter_24 *);
  ScalarSignal (N.to_nat 417%N) 32 (* io_nextPrivilege_csr_mhpmcounter_25 *);
  ScalarSignal (N.to_nat 418%N) 32 (* io_nextPrivilege_csr_mhpmcounter_26 *);
  ScalarSignal (N.to_nat 419%N) 32 (* io_nextPrivilege_csr_mhpmcounter_27 *);
  ScalarSignal (N.to_nat 420%N) 32 (* io_nextPrivilege_csr_mhpmcounter_28 *);
  ScalarSignal (N.to_nat 421%N) 32 (* io_nextPrivilege_csr_mcycleh *);
  ScalarSignal (N.to_nat 422%N) 32 (* io_nextPrivilege_csr_minstreth *);
  ScalarSignal (N.to_nat 423%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_0 *);
  ScalarSignal (N.to_nat 424%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_1 *);
  ScalarSignal (N.to_nat 425%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_2 *);
  ScalarSignal (N.to_nat 426%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_3 *);
  ScalarSignal (N.to_nat 427%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_4 *);
  ScalarSignal (N.to_nat 428%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_5 *);
  ScalarSignal (N.to_nat 429%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_6 *);
  ScalarSignal (N.to_nat 430%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_7 *);
  ScalarSignal (N.to_nat 431%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_8 *);
  ScalarSignal (N.to_nat 432%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_9 *);
  ScalarSignal (N.to_nat 433%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_10 *);
  ScalarSignal (N.to_nat 434%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_11 *);
  ScalarSignal (N.to_nat 435%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_12 *);
  ScalarSignal (N.to_nat 436%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_13 *);
  ScalarSignal (N.to_nat 437%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_14 *);
  ScalarSignal (N.to_nat 438%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_15 *);
  ScalarSignal (N.to_nat 439%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_16 *);
  ScalarSignal (N.to_nat 440%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_17 *);
  ScalarSignal (N.to_nat 441%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_18 *);
  ScalarSignal (N.to_nat 442%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_19 *);
  ScalarSignal (N.to_nat 443%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_20 *);
  ScalarSignal (N.to_nat 444%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_21 *);
  ScalarSignal (N.to_nat 445%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_22 *);
  ScalarSignal (N.to_nat 446%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_23 *);
  ScalarSignal (N.to_nat 447%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_24 *);
  ScalarSignal (N.to_nat 448%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_25 *);
  ScalarSignal (N.to_nat 449%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_26 *);
  ScalarSignal (N.to_nat 450%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_27 *);
  ScalarSignal (N.to_nat 451%N) 32 (* io_nextPrivilege_csr_mhpmcounterh_28 *);
  ScalarSignal (N.to_nat 452%N) 32 (* io_nextPrivilege_csr_mcountinhibit *);
  ScalarSignal (N.to_nat 453%N) 32 (* io_nextPrivilege_csr_mhpmevent_0 *);
  ScalarSignal (N.to_nat 454%N) 32 (* io_nextPrivilege_csr_mhpmevent_1 *);
  ScalarSignal (N.to_nat 455%N) 32 (* io_nextPrivilege_csr_mhpmevent_2 *);
  ScalarSignal (N.to_nat 456%N) 32 (* io_nextPrivilege_csr_mhpmevent_3 *);
  ScalarSignal (N.to_nat 457%N) 32 (* io_nextPrivilege_csr_mhpmevent_4 *);
  ScalarSignal (N.to_nat 458%N) 32 (* io_nextPrivilege_csr_mhpmevent_5 *);
  ScalarSignal (N.to_nat 459%N) 32 (* io_nextPrivilege_csr_mhpmevent_6 *);
  ScalarSignal (N.to_nat 460%N) 32 (* io_nextPrivilege_csr_mhpmevent_7 *);
  ScalarSignal (N.to_nat 461%N) 32 (* io_nextPrivilege_csr_mhpmevent_8 *);
  ScalarSignal (N.to_nat 462%N) 32 (* io_nextPrivilege_csr_mhpmevent_9 *);
  ScalarSignal (N.to_nat 463%N) 32 (* io_nextPrivilege_csr_mhpmevent_10 *);
  ScalarSignal (N.to_nat 464%N) 32 (* io_nextPrivilege_csr_mhpmevent_11 *);
  ScalarSignal (N.to_nat 465%N) 32 (* io_nextPrivilege_csr_mhpmevent_12 *);
  ScalarSignal (N.to_nat 466%N) 32 (* io_nextPrivilege_csr_mhpmevent_13 *);
  ScalarSignal (N.to_nat 467%N) 32 (* io_nextPrivilege_csr_mhpmevent_14 *);
  ScalarSignal (N.to_nat 468%N) 32 (* io_nextPrivilege_csr_mhpmevent_15 *);
  ScalarSignal (N.to_nat 469%N) 32 (* io_nextPrivilege_csr_mhpmevent_16 *);
  ScalarSignal (N.to_nat 470%N) 32 (* io_nextPrivilege_csr_mhpmevent_17 *);
  ScalarSignal (N.to_nat 471%N) 32 (* io_nextPrivilege_csr_mhpmevent_18 *);
  ScalarSignal (N.to_nat 472%N) 32 (* io_nextPrivilege_csr_mhpmevent_19 *);
  ScalarSignal (N.to_nat 473%N) 32 (* io_nextPrivilege_csr_mhpmevent_20 *);
  ScalarSignal (N.to_nat 474%N) 32 (* io_nextPrivilege_csr_mhpmevent_21 *);
  ScalarSignal (N.to_nat 475%N) 32 (* io_nextPrivilege_csr_mhpmevent_22 *);
  ScalarSignal (N.to_nat 476%N) 32 (* io_nextPrivilege_csr_mhpmevent_23 *);
  ScalarSignal (N.to_nat 477%N) 32 (* io_nextPrivilege_csr_mhpmevent_24 *);
  ScalarSignal (N.to_nat 478%N) 32 (* io_nextPrivilege_csr_mhpmevent_25 *);
  ScalarSignal (N.to_nat 479%N) 32 (* io_nextPrivilege_csr_mhpmevent_26 *);
  ScalarSignal (N.to_nat 480%N) 32 (* io_nextPrivilege_csr_mhpmevent_27 *);
  ScalarSignal (N.to_nat 481%N) 32 (* io_nextPrivilege_csr_mhpmevent_28 *);
  ScalarSignal (N.to_nat 482%N) 32 (* io_nextPrivilege_csr_mhpmeventh_0 *);
  ScalarSignal (N.to_nat 483%N) 32 (* io_nextPrivilege_csr_mhpmeventh_1 *);
  ScalarSignal (N.to_nat 484%N) 32 (* io_nextPrivilege_csr_mhpmeventh_2 *);
  ScalarSignal (N.to_nat 485%N) 32 (* io_nextPrivilege_csr_mhpmeventh_3 *);
  ScalarSignal (N.to_nat 486%N) 32 (* io_nextPrivilege_csr_mhpmeventh_4 *);
  ScalarSignal (N.to_nat 487%N) 32 (* io_nextPrivilege_csr_mhpmeventh_5 *);
  ScalarSignal (N.to_nat 488%N) 32 (* io_nextPrivilege_csr_mhpmeventh_6 *);
  ScalarSignal (N.to_nat 489%N) 32 (* io_nextPrivilege_csr_mhpmeventh_7 *);
  ScalarSignal (N.to_nat 490%N) 32 (* io_nextPrivilege_csr_mhpmeventh_8 *);
  ScalarSignal (N.to_nat 491%N) 32 (* io_nextPrivilege_csr_mhpmeventh_9 *);
  ScalarSignal (N.to_nat 492%N) 32 (* io_nextPrivilege_csr_mhpmeventh_10 *);
  ScalarSignal (N.to_nat 493%N) 32 (* io_nextPrivilege_csr_mhpmeventh_11 *);
  ScalarSignal (N.to_nat 494%N) 32 (* io_nextPrivilege_csr_mhpmeventh_12 *);
  ScalarSignal (N.to_nat 495%N) 32 (* io_nextPrivilege_csr_mhpmeventh_13 *);
  ScalarSignal (N.to_nat 496%N) 32 (* io_nextPrivilege_csr_mhpmeventh_14 *);
  ScalarSignal (N.to_nat 497%N) 32 (* io_nextPrivilege_csr_mhpmeventh_15 *);
  ScalarSignal (N.to_nat 498%N) 32 (* io_nextPrivilege_csr_mhpmeventh_16 *);
  ScalarSignal (N.to_nat 499%N) 32 (* io_nextPrivilege_csr_mhpmeventh_17 *);
  ScalarSignal (N.to_nat 500%N) 32 (* io_nextPrivilege_csr_mhpmeventh_18 *);
  ScalarSignal (N.to_nat 501%N) 32 (* io_nextPrivilege_csr_mhpmeventh_19 *);
  ScalarSignal (N.to_nat 502%N) 32 (* io_nextPrivilege_csr_mhpmeventh_20 *);
  ScalarSignal (N.to_nat 503%N) 32 (* io_nextPrivilege_csr_mhpmeventh_21 *);
  ScalarSignal (N.to_nat 504%N) 32 (* io_nextPrivilege_csr_mhpmeventh_22 *);
  ScalarSignal (N.to_nat 505%N) 32 (* io_nextPrivilege_csr_mhpmeventh_23 *);
  ScalarSignal (N.to_nat 506%N) 32 (* io_nextPrivilege_csr_mhpmeventh_24 *);
  ScalarSignal (N.to_nat 507%N) 32 (* io_nextPrivilege_csr_mhpmeventh_25 *);
  ScalarSignal (N.to_nat 508%N) 32 (* io_nextPrivilege_csr_mhpmeventh_26 *);
  ScalarSignal (N.to_nat 509%N) 32 (* io_nextPrivilege_csr_mhpmeventh_27 *);
  ScalarSignal (N.to_nat 510%N) 32 (* io_nextPrivilege_csr_mhpmeventh_28 *);
  ScalarSignal (N.to_nat 511%N) 32 (* io_nextPrivilege_csr_stvec *)
].

Definition settled_signals_4 : list SignalShape := [
  ScalarSignal (N.to_nat 512%N) 32 (* io_nextPrivilege_csr_scounteren *);
  ScalarSignal (N.to_nat 513%N) 32 (* io_nextPrivilege_csr_senvcfg *);
  ScalarSignal (N.to_nat 514%N) 32 (* io_nextPrivilege_csr_scountinhibit *);
  ScalarSignal (N.to_nat 515%N) 32 (* io_nextPrivilege_csr_sscratch *);
  ScalarSignal (N.to_nat 516%N) 32 (* io_nextPrivilege_csr_sepc *);
  ScalarSignal (N.to_nat 517%N) 32 (* io_nextPrivilege_csr_scause *);
  ScalarSignal (N.to_nat 518%N) 32 (* io_nextPrivilege_csr_stval *);
  ScalarSignal (N.to_nat 519%N) 32 (* io_nextPrivilege_csr_satp *);
  ScalarSignal (N.to_nat 520%N) 32 (* io_nextPrivilege_csr_stimecmp *);
  ScalarSignal (N.to_nat 521%N) 32 (* io_nextPrivilege_csr_stimecmph *);
  ScalarSignal (N.to_nat 522%N) 1 (* io_interrupt *);
  ScalarSignal (N.to_nat 523%N) 1 (* io_fetch_0_valid *);
  ScalarSignal (N.to_nat 524%N) 32 (* io_fetch_0_addr *);
  ScalarSignal (N.to_nat 525%N) 16 (* io_fetch_0_data *);
  ScalarSignal (N.to_nat 526%N) 1 (* io_fetch_0_fault *);
  ScalarSignal (N.to_nat 527%N) 1 (* io_fetch_1_valid *);
  ScalarSignal (N.to_nat 528%N) 32 (* io_fetch_1_addr *);
  ScalarSignal (N.to_nat 529%N) 16 (* io_fetch_1_data *);
  ScalarSignal (N.to_nat 530%N) 1 (* io_fetch_1_fault *);
  ScalarSignal (N.to_nat 531%N) 33 (* __fv_specCore_div__T_661_zero_unknown *);
  ScalarSignal (N.to_nat 532%N) 32 (* __fv_specCore_div__T_679_zero_unknown *);
  ScalarSignal (N.to_nat 533%N) 32 (* __fv_specCore_rem__T_694_zero_unknown *);
  ScalarSignal (N.to_nat 534%N) 32 (* __fv_specCore_rem__T_710_zero_unknown *);
  ScalarSignal (N.to_nat 535%N) 1 (* specCore_io_valid *);
  ScalarSignal (N.to_nat 536%N) 12 (* specCore_io_irqLines *);
  ScalarSignal (N.to_nat 537%N) 32 (* specCore_io_iFetchpc *);
  ScalarSignal (N.to_nat 538%N) 1 (* specCore_io_fetch_0_valid *);
  ScalarSignal (N.to_nat 539%N) 32 (* specCore_io_fetch_0_addr *);
  ScalarSignal (N.to_nat 540%N) 16 (* specCore_io_fetch_0_data *);
  ScalarSignal (N.to_nat 541%N) 1 (* specCore_io_fetch_0_fault *);
  ScalarSignal (N.to_nat 542%N) 1 (* specCore_io_fetch_1_valid *);
  ScalarSignal (N.to_nat 543%N) 32 (* specCore_io_fetch_1_addr *);
  ScalarSignal (N.to_nat 544%N) 16 (* specCore_io_fetch_1_data *);
  ScalarSignal (N.to_nat 545%N) 1 (* specCore_io_fetch_1_fault *);
  ScalarSignal (N.to_nat 546%N) 1 (* specCore_io_fetchValid *);
  ScalarSignal (N.to_nat 547%N) 32 (* specCore_io_event_intrNO *);
  ScalarSignal (N.to_nat 548%N) 1 (* specCore_io_mem_read_valid *);
  ScalarSignal (N.to_nat 549%N) 32 (* specCore_io_mem_read_addr *);
  ScalarSignal (N.to_nat 550%N) 6 (* specCore_io_mem_read_memWidth *);
  ScalarSignal (N.to_nat 551%N) 32 (* specCore_io_mem_read_data *);
  ScalarSignal (N.to_nat 552%N) 1 (* specCore_io_mem_write_valid *);
  ScalarSignal (N.to_nat 553%N) 32 (* specCore_io_mem_write_addr *);
  ScalarSignal (N.to_nat 554%N) 6 (* specCore_io_mem_write_memWidth *);
  ScalarSignal (N.to_nat 555%N) 32 (* specCore_io_mem_write_data *);
  ScalarSignal (N.to_nat 556%N) 16 (* specCore_io_fence_order *);
  ScalarSignal (N.to_nat 557%N) 1 (* specCore_io_fence_instruction *);
  ScalarSignal (N.to_nat 558%N) 1 (* specCore_io_fence_translation *);
  ScalarSignal (N.to_nat 559%N) 1 (* specCore_io_fence_allVA *);
  ScalarSignal (N.to_nat 560%N) 1 (* specCore_io_fence_allASID *);
  ScalarSignal (N.to_nat 561%N) 20 (* specCore_io_fence_vpn *);
  ScalarSignal (N.to_nat 562%N) 9 (* specCore_io_fence_asid *);
  ScalarSignal (N.to_nat 563%N) 1 (* specCore_io_tlb_Anotherread_1_valid *);
  ScalarSignal (N.to_nat 564%N) 32 (* specCore_io_tlb_Anotherread_1_addr *);
  ScalarSignal (N.to_nat 565%N) 32 (* specCore_io_tlb_Anotherread_1_data *);
  ScalarSignal (N.to_nat 566%N) 1 (* specCore_io_tlb_Anotherread_2_valid *);
  ScalarSignal (N.to_nat 567%N) 32 (* specCore_io_tlb_Anotherread_2_addr *);
  ScalarSignal (N.to_nat 568%N) 32 (* specCore_io_tlb_Anotherread_2_data *);
  ScalarSignal (N.to_nat 569%N) 1 (* specCore_io_tlb_Anotherread_4_valid *);
  ScalarSignal (N.to_nat 570%N) 32 (* specCore_io_tlb_Anotherread_4_addr *);
  ScalarSignal (N.to_nat 571%N) 32 (* specCore_io_tlb_Anotherread_4_data *);
  ScalarSignal (N.to_nat 572%N) 1 (* specCore_io_tlb_Anotherread_5_valid *);
  ScalarSignal (N.to_nat 573%N) 32 (* specCore_io_tlb_Anotherread_5_addr *);
  ScalarSignal (N.to_nat 574%N) 32 (* specCore_io_tlb_Anotherread_5_data *);
  ScalarSignal (N.to_nat 575%N) 32 (* specCore_io_now_pc *);
  ScalarSignal (N.to_nat 576%N) 32 (* specCore_io_now_reg_1 *);
  ScalarSignal (N.to_nat 577%N) 32 (* specCore_io_now_reg_2 *);
  ScalarSignal (N.to_nat 578%N) 32 (* specCore_io_now_reg_3 *);
  ScalarSignal (N.to_nat 579%N) 32 (* specCore_io_now_reg_4 *);
  ScalarSignal (N.to_nat 580%N) 32 (* specCore_io_now_reg_5 *);
  ScalarSignal (N.to_nat 581%N) 32 (* specCore_io_now_reg_6 *);
  ScalarSignal (N.to_nat 582%N) 32 (* specCore_io_now_reg_7 *);
  ScalarSignal (N.to_nat 583%N) 32 (* specCore_io_now_reg_8 *);
  ScalarSignal (N.to_nat 584%N) 32 (* specCore_io_now_reg_9 *);
  ScalarSignal (N.to_nat 585%N) 32 (* specCore_io_now_reg_10 *);
  ScalarSignal (N.to_nat 586%N) 32 (* specCore_io_now_reg_11 *);
  ScalarSignal (N.to_nat 587%N) 32 (* specCore_io_now_reg_12 *);
  ScalarSignal (N.to_nat 588%N) 32 (* specCore_io_now_reg_13 *);
  ScalarSignal (N.to_nat 589%N) 32 (* specCore_io_now_reg_14 *);
  ScalarSignal (N.to_nat 590%N) 32 (* specCore_io_now_reg_15 *);
  ScalarSignal (N.to_nat 591%N) 32 (* specCore_io_now_reg_16 *);
  ScalarSignal (N.to_nat 592%N) 32 (* specCore_io_now_reg_17 *);
  ScalarSignal (N.to_nat 593%N) 32 (* specCore_io_now_reg_18 *);
  ScalarSignal (N.to_nat 594%N) 32 (* specCore_io_now_reg_19 *);
  ScalarSignal (N.to_nat 595%N) 32 (* specCore_io_now_reg_20 *);
  ScalarSignal (N.to_nat 596%N) 32 (* specCore_io_now_reg_21 *);
  ScalarSignal (N.to_nat 597%N) 32 (* specCore_io_now_reg_22 *);
  ScalarSignal (N.to_nat 598%N) 32 (* specCore_io_now_reg_23 *);
  ScalarSignal (N.to_nat 599%N) 32 (* specCore_io_now_reg_24 *);
  ScalarSignal (N.to_nat 600%N) 32 (* specCore_io_now_reg_25 *);
  ScalarSignal (N.to_nat 601%N) 32 (* specCore_io_now_reg_26 *);
  ScalarSignal (N.to_nat 602%N) 32 (* specCore_io_now_reg_27 *);
  ScalarSignal (N.to_nat 603%N) 32 (* specCore_io_now_reg_28 *);
  ScalarSignal (N.to_nat 604%N) 32 (* specCore_io_now_reg_29 *);
  ScalarSignal (N.to_nat 605%N) 32 (* specCore_io_now_reg_30 *);
  ScalarSignal (N.to_nat 606%N) 32 (* specCore_io_now_reg_31 *);
  ScalarSignal (N.to_nat 607%N) 2 (* specCore_io_now_privilege_mode *);
  ScalarSignal (N.to_nat 608%N) 32 (* specCore_io_now_privilege_csr_mvendorid *);
  ScalarSignal (N.to_nat 609%N) 32 (* specCore_io_now_privilege_csr_marchid *);
  ScalarSignal (N.to_nat 610%N) 32 (* specCore_io_now_privilege_csr_mimpid *);
  ScalarSignal (N.to_nat 611%N) 32 (* specCore_io_now_privilege_csr_mhartid *);
  ScalarSignal (N.to_nat 612%N) 32 (* specCore_io_now_privilege_csr_mconfigptr *);
  ScalarSignal (N.to_nat 613%N) 32 (* specCore_io_now_privilege_csr_mstatus *);
  ScalarSignal (N.to_nat 614%N) 32 (* specCore_io_now_privilege_csr_misa *);
  ScalarSignal (N.to_nat 615%N) 32 (* specCore_io_now_privilege_csr_medeleg *);
  ScalarSignal (N.to_nat 616%N) 32 (* specCore_io_now_privilege_csr_mideleg *);
  ScalarSignal (N.to_nat 617%N) 32 (* specCore_io_now_privilege_csr_mie *);
  ScalarSignal (N.to_nat 618%N) 32 (* specCore_io_now_privilege_csr_mtvec *);
  ScalarSignal (N.to_nat 619%N) 32 (* specCore_io_now_privilege_csr_mcounteren *);
  ScalarSignal (N.to_nat 620%N) 32 (* specCore_io_now_privilege_csr_mstatush *);
  ScalarSignal (N.to_nat 621%N) 32 (* specCore_io_now_privilege_csr_mscratch *);
  ScalarSignal (N.to_nat 622%N) 32 (* specCore_io_now_privilege_csr_mepc *);
  ScalarSignal (N.to_nat 623%N) 32 (* specCore_io_now_privilege_csr_mcause *);
  ScalarSignal (N.to_nat 624%N) 32 (* specCore_io_now_privilege_csr_mip *);
  ScalarSignal (N.to_nat 625%N) 32 (* specCore_io_now_privilege_csr_mtval *);
  ScalarSignal (N.to_nat 626%N) 32 (* specCore_io_now_privilege_csr_menvcfg *);
  ScalarSignal (N.to_nat 627%N) 32 (* specCore_io_now_privilege_csr_menvcfgh *);
  ScalarSignal (N.to_nat 628%N) 32 (* specCore_io_now_privilege_csr_mseccfg *);
  ScalarSignal (N.to_nat 629%N) 32 (* specCore_io_now_privilege_csr_mseccfgh *);
  ScalarSignal (N.to_nat 630%N) 32 (* specCore_io_now_privilege_csr_pmpcfg_0 *);
  ScalarSignal (N.to_nat 631%N) 32 (* specCore_io_now_privilege_csr_pmpcfg_1 *);
  ScalarSignal (N.to_nat 632%N) 32 (* specCore_io_now_privilege_csr_pmpcfg_2 *);
  ScalarSignal (N.to_nat 633%N) 32 (* specCore_io_now_privilege_csr_pmpcfg_3 *);
  ScalarSignal (N.to_nat 634%N) 32 (* specCore_io_now_privilege_csr_pmpcfg_4 *);
  ScalarSignal (N.to_nat 635%N) 32 (* specCore_io_now_privilege_csr_pmpcfg_5 *);
  ScalarSignal (N.to_nat 636%N) 32 (* specCore_io_now_privilege_csr_pmpcfg_6 *);
  ScalarSignal (N.to_nat 637%N) 32 (* specCore_io_now_privilege_csr_pmpcfg_7 *);
  ScalarSignal (N.to_nat 638%N) 32 (* specCore_io_now_privilege_csr_pmpcfg_8 *);
  ScalarSignal (N.to_nat 639%N) 32 (* specCore_io_now_privilege_csr_pmpcfg_9 *)
].

Definition settled_signals_5 : list SignalShape := [
  ScalarSignal (N.to_nat 640%N) 32 (* specCore_io_now_privilege_csr_pmpcfg_10 *);
  ScalarSignal (N.to_nat 641%N) 32 (* specCore_io_now_privilege_csr_pmpcfg_11 *);
  ScalarSignal (N.to_nat 642%N) 32 (* specCore_io_now_privilege_csr_pmpcfg_12 *);
  ScalarSignal (N.to_nat 643%N) 32 (* specCore_io_now_privilege_csr_pmpcfg_13 *);
  ScalarSignal (N.to_nat 644%N) 32 (* specCore_io_now_privilege_csr_pmpcfg_14 *);
  ScalarSignal (N.to_nat 645%N) 32 (* specCore_io_now_privilege_csr_pmpcfg_15 *);
  ScalarSignal (N.to_nat 646%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_0 *);
  ScalarSignal (N.to_nat 647%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_1 *);
  ScalarSignal (N.to_nat 648%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_2 *);
  ScalarSignal (N.to_nat 649%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_3 *);
  ScalarSignal (N.to_nat 650%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_4 *);
  ScalarSignal (N.to_nat 651%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_5 *);
  ScalarSignal (N.to_nat 652%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_6 *);
  ScalarSignal (N.to_nat 653%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_7 *);
  ScalarSignal (N.to_nat 654%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_8 *);
  ScalarSignal (N.to_nat 655%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_9 *);
  ScalarSignal (N.to_nat 656%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_10 *);
  ScalarSignal (N.to_nat 657%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_11 *);
  ScalarSignal (N.to_nat 658%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_12 *);
  ScalarSignal (N.to_nat 659%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_13 *);
  ScalarSignal (N.to_nat 660%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_14 *);
  ScalarSignal (N.to_nat 661%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_15 *);
  ScalarSignal (N.to_nat 662%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_16 *);
  ScalarSignal (N.to_nat 663%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_17 *);
  ScalarSignal (N.to_nat 664%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_18 *);
  ScalarSignal (N.to_nat 665%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_19 *);
  ScalarSignal (N.to_nat 666%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_20 *);
  ScalarSignal (N.to_nat 667%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_21 *);
  ScalarSignal (N.to_nat 668%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_22 *);
  ScalarSignal (N.to_nat 669%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_23 *);
  ScalarSignal (N.to_nat 670%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_24 *);
  ScalarSignal (N.to_nat 671%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_25 *);
  ScalarSignal (N.to_nat 672%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_26 *);
  ScalarSignal (N.to_nat 673%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_27 *);
  ScalarSignal (N.to_nat 674%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_28 *);
  ScalarSignal (N.to_nat 675%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_29 *);
  ScalarSignal (N.to_nat 676%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_30 *);
  ScalarSignal (N.to_nat 677%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_31 *);
  ScalarSignal (N.to_nat 678%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_32 *);
  ScalarSignal (N.to_nat 679%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_33 *);
  ScalarSignal (N.to_nat 680%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_34 *);
  ScalarSignal (N.to_nat 681%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_35 *);
  ScalarSignal (N.to_nat 682%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_36 *);
  ScalarSignal (N.to_nat 683%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_37 *);
  ScalarSignal (N.to_nat 684%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_38 *);
  ScalarSignal (N.to_nat 685%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_39 *);
  ScalarSignal (N.to_nat 686%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_40 *);
  ScalarSignal (N.to_nat 687%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_41 *);
  ScalarSignal (N.to_nat 688%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_42 *);
  ScalarSignal (N.to_nat 689%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_43 *);
  ScalarSignal (N.to_nat 690%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_44 *);
  ScalarSignal (N.to_nat 691%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_45 *);
  ScalarSignal (N.to_nat 692%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_46 *);
  ScalarSignal (N.to_nat 693%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_47 *);
  ScalarSignal (N.to_nat 694%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_48 *);
  ScalarSignal (N.to_nat 695%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_49 *);
  ScalarSignal (N.to_nat 696%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_50 *);
  ScalarSignal (N.to_nat 697%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_51 *);
  ScalarSignal (N.to_nat 698%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_52 *);
  ScalarSignal (N.to_nat 699%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_53 *);
  ScalarSignal (N.to_nat 700%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_54 *);
  ScalarSignal (N.to_nat 701%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_55 *);
  ScalarSignal (N.to_nat 702%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_56 *);
  ScalarSignal (N.to_nat 703%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_57 *);
  ScalarSignal (N.to_nat 704%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_58 *);
  ScalarSignal (N.to_nat 705%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_59 *);
  ScalarSignal (N.to_nat 706%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_60 *);
  ScalarSignal (N.to_nat 707%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_61 *);
  ScalarSignal (N.to_nat 708%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_62 *);
  ScalarSignal (N.to_nat 709%N) 32 (* specCore_io_now_privilege_csr_pmpaddr_63 *);
  ScalarSignal (N.to_nat 710%N) 32 (* specCore_io_now_privilege_csr_mcycle *);
  ScalarSignal (N.to_nat 711%N) 32 (* specCore_io_now_privilege_csr_minstret *);
  ScalarSignal (N.to_nat 712%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_0 *);
  ScalarSignal (N.to_nat 713%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_1 *);
  ScalarSignal (N.to_nat 714%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_2 *);
  ScalarSignal (N.to_nat 715%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_3 *);
  ScalarSignal (N.to_nat 716%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_4 *);
  ScalarSignal (N.to_nat 717%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_5 *);
  ScalarSignal (N.to_nat 718%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_6 *);
  ScalarSignal (N.to_nat 719%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_7 *);
  ScalarSignal (N.to_nat 720%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_8 *);
  ScalarSignal (N.to_nat 721%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_9 *);
  ScalarSignal (N.to_nat 722%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_10 *);
  ScalarSignal (N.to_nat 723%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_11 *);
  ScalarSignal (N.to_nat 724%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_12 *);
  ScalarSignal (N.to_nat 725%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_13 *);
  ScalarSignal (N.to_nat 726%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_14 *);
  ScalarSignal (N.to_nat 727%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_15 *);
  ScalarSignal (N.to_nat 728%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_16 *);
  ScalarSignal (N.to_nat 729%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_17 *);
  ScalarSignal (N.to_nat 730%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_18 *);
  ScalarSignal (N.to_nat 731%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_19 *);
  ScalarSignal (N.to_nat 732%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_20 *);
  ScalarSignal (N.to_nat 733%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_21 *);
  ScalarSignal (N.to_nat 734%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_22 *);
  ScalarSignal (N.to_nat 735%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_23 *);
  ScalarSignal (N.to_nat 736%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_24 *);
  ScalarSignal (N.to_nat 737%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_25 *);
  ScalarSignal (N.to_nat 738%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_26 *);
  ScalarSignal (N.to_nat 739%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_27 *);
  ScalarSignal (N.to_nat 740%N) 32 (* specCore_io_now_privilege_csr_mhpmcounter_28 *);
  ScalarSignal (N.to_nat 741%N) 32 (* specCore_io_now_privilege_csr_mcycleh *);
  ScalarSignal (N.to_nat 742%N) 32 (* specCore_io_now_privilege_csr_minstreth *);
  ScalarSignal (N.to_nat 743%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_0 *);
  ScalarSignal (N.to_nat 744%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_1 *);
  ScalarSignal (N.to_nat 745%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_2 *);
  ScalarSignal (N.to_nat 746%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_3 *);
  ScalarSignal (N.to_nat 747%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_4 *);
  ScalarSignal (N.to_nat 748%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_5 *);
  ScalarSignal (N.to_nat 749%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_6 *);
  ScalarSignal (N.to_nat 750%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_7 *);
  ScalarSignal (N.to_nat 751%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_8 *);
  ScalarSignal (N.to_nat 752%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_9 *);
  ScalarSignal (N.to_nat 753%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_10 *);
  ScalarSignal (N.to_nat 754%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_11 *);
  ScalarSignal (N.to_nat 755%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_12 *);
  ScalarSignal (N.to_nat 756%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_13 *);
  ScalarSignal (N.to_nat 757%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_14 *);
  ScalarSignal (N.to_nat 758%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_15 *);
  ScalarSignal (N.to_nat 759%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_16 *);
  ScalarSignal (N.to_nat 760%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_17 *);
  ScalarSignal (N.to_nat 761%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_18 *);
  ScalarSignal (N.to_nat 762%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_19 *);
  ScalarSignal (N.to_nat 763%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_20 *);
  ScalarSignal (N.to_nat 764%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_21 *);
  ScalarSignal (N.to_nat 765%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_22 *);
  ScalarSignal (N.to_nat 766%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_23 *);
  ScalarSignal (N.to_nat 767%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_24 *)
].

Definition settled_signals_6 : list SignalShape := [
  ScalarSignal (N.to_nat 768%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_25 *);
  ScalarSignal (N.to_nat 769%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_26 *);
  ScalarSignal (N.to_nat 770%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_27 *);
  ScalarSignal (N.to_nat 771%N) 32 (* specCore_io_now_privilege_csr_mhpmcounterh_28 *);
  ScalarSignal (N.to_nat 772%N) 32 (* specCore_io_now_privilege_csr_mcountinhibit *);
  ScalarSignal (N.to_nat 773%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_0 *);
  ScalarSignal (N.to_nat 774%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_1 *);
  ScalarSignal (N.to_nat 775%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_2 *);
  ScalarSignal (N.to_nat 776%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_3 *);
  ScalarSignal (N.to_nat 777%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_4 *);
  ScalarSignal (N.to_nat 778%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_5 *);
  ScalarSignal (N.to_nat 779%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_6 *);
  ScalarSignal (N.to_nat 780%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_7 *);
  ScalarSignal (N.to_nat 781%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_8 *);
  ScalarSignal (N.to_nat 782%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_9 *);
  ScalarSignal (N.to_nat 783%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_10 *);
  ScalarSignal (N.to_nat 784%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_11 *);
  ScalarSignal (N.to_nat 785%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_12 *);
  ScalarSignal (N.to_nat 786%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_13 *);
  ScalarSignal (N.to_nat 787%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_14 *);
  ScalarSignal (N.to_nat 788%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_15 *);
  ScalarSignal (N.to_nat 789%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_16 *);
  ScalarSignal (N.to_nat 790%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_17 *);
  ScalarSignal (N.to_nat 791%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_18 *);
  ScalarSignal (N.to_nat 792%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_19 *);
  ScalarSignal (N.to_nat 793%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_20 *);
  ScalarSignal (N.to_nat 794%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_21 *);
  ScalarSignal (N.to_nat 795%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_22 *);
  ScalarSignal (N.to_nat 796%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_23 *);
  ScalarSignal (N.to_nat 797%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_24 *);
  ScalarSignal (N.to_nat 798%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_25 *);
  ScalarSignal (N.to_nat 799%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_26 *);
  ScalarSignal (N.to_nat 800%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_27 *);
  ScalarSignal (N.to_nat 801%N) 32 (* specCore_io_now_privilege_csr_mhpmevent_28 *);
  ScalarSignal (N.to_nat 802%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_0 *);
  ScalarSignal (N.to_nat 803%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_1 *);
  ScalarSignal (N.to_nat 804%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_2 *);
  ScalarSignal (N.to_nat 805%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_3 *);
  ScalarSignal (N.to_nat 806%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_4 *);
  ScalarSignal (N.to_nat 807%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_5 *);
  ScalarSignal (N.to_nat 808%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_6 *);
  ScalarSignal (N.to_nat 809%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_7 *);
  ScalarSignal (N.to_nat 810%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_8 *);
  ScalarSignal (N.to_nat 811%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_9 *);
  ScalarSignal (N.to_nat 812%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_10 *);
  ScalarSignal (N.to_nat 813%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_11 *);
  ScalarSignal (N.to_nat 814%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_12 *);
  ScalarSignal (N.to_nat 815%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_13 *);
  ScalarSignal (N.to_nat 816%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_14 *);
  ScalarSignal (N.to_nat 817%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_15 *);
  ScalarSignal (N.to_nat 818%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_16 *);
  ScalarSignal (N.to_nat 819%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_17 *);
  ScalarSignal (N.to_nat 820%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_18 *);
  ScalarSignal (N.to_nat 821%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_19 *);
  ScalarSignal (N.to_nat 822%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_20 *);
  ScalarSignal (N.to_nat 823%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_21 *);
  ScalarSignal (N.to_nat 824%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_22 *);
  ScalarSignal (N.to_nat 825%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_23 *);
  ScalarSignal (N.to_nat 826%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_24 *);
  ScalarSignal (N.to_nat 827%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_25 *);
  ScalarSignal (N.to_nat 828%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_26 *);
  ScalarSignal (N.to_nat 829%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_27 *);
  ScalarSignal (N.to_nat 830%N) 32 (* specCore_io_now_privilege_csr_mhpmeventh_28 *);
  ScalarSignal (N.to_nat 831%N) 32 (* specCore_io_now_privilege_csr_stvec *);
  ScalarSignal (N.to_nat 832%N) 32 (* specCore_io_now_privilege_csr_scounteren *);
  ScalarSignal (N.to_nat 833%N) 32 (* specCore_io_now_privilege_csr_senvcfg *);
  ScalarSignal (N.to_nat 834%N) 32 (* specCore_io_now_privilege_csr_scountinhibit *);
  ScalarSignal (N.to_nat 835%N) 32 (* specCore_io_now_privilege_csr_sscratch *);
  ScalarSignal (N.to_nat 836%N) 32 (* specCore_io_now_privilege_csr_sepc *);
  ScalarSignal (N.to_nat 837%N) 32 (* specCore_io_now_privilege_csr_scause *);
  ScalarSignal (N.to_nat 838%N) 32 (* specCore_io_now_privilege_csr_stval *);
  ScalarSignal (N.to_nat 839%N) 32 (* specCore_io_now_privilege_csr_satp *);
  ScalarSignal (N.to_nat 840%N) 32 (* specCore_io_now_privilege_csr_stimecmp *);
  ScalarSignal (N.to_nat 841%N) 32 (* specCore_io_now_privilege_csr_stimecmph *);
  ScalarSignal (N.to_nat 842%N) 32 (* specCore_io_next_pc *);
  ScalarSignal (N.to_nat 843%N) 32 (* specCore_io_next_reg_0 *);
  ScalarSignal (N.to_nat 844%N) 32 (* specCore_io_next_reg_1 *);
  ScalarSignal (N.to_nat 845%N) 32 (* specCore_io_next_reg_2 *);
  ScalarSignal (N.to_nat 846%N) 32 (* specCore_io_next_reg_3 *);
  ScalarSignal (N.to_nat 847%N) 32 (* specCore_io_next_reg_4 *);
  ScalarSignal (N.to_nat 848%N) 32 (* specCore_io_next_reg_5 *);
  ScalarSignal (N.to_nat 849%N) 32 (* specCore_io_next_reg_6 *);
  ScalarSignal (N.to_nat 850%N) 32 (* specCore_io_next_reg_7 *);
  ScalarSignal (N.to_nat 851%N) 32 (* specCore_io_next_reg_8 *);
  ScalarSignal (N.to_nat 852%N) 32 (* specCore_io_next_reg_9 *);
  ScalarSignal (N.to_nat 853%N) 32 (* specCore_io_next_reg_10 *);
  ScalarSignal (N.to_nat 854%N) 32 (* specCore_io_next_reg_11 *);
  ScalarSignal (N.to_nat 855%N) 32 (* specCore_io_next_reg_12 *);
  ScalarSignal (N.to_nat 856%N) 32 (* specCore_io_next_reg_13 *);
  ScalarSignal (N.to_nat 857%N) 32 (* specCore_io_next_reg_14 *);
  ScalarSignal (N.to_nat 858%N) 32 (* specCore_io_next_reg_15 *);
  ScalarSignal (N.to_nat 859%N) 32 (* specCore_io_next_reg_16 *);
  ScalarSignal (N.to_nat 860%N) 32 (* specCore_io_next_reg_17 *);
  ScalarSignal (N.to_nat 861%N) 32 (* specCore_io_next_reg_18 *);
  ScalarSignal (N.to_nat 862%N) 32 (* specCore_io_next_reg_19 *);
  ScalarSignal (N.to_nat 863%N) 32 (* specCore_io_next_reg_20 *);
  ScalarSignal (N.to_nat 864%N) 32 (* specCore_io_next_reg_21 *);
  ScalarSignal (N.to_nat 865%N) 32 (* specCore_io_next_reg_22 *);
  ScalarSignal (N.to_nat 866%N) 32 (* specCore_io_next_reg_23 *);
  ScalarSignal (N.to_nat 867%N) 32 (* specCore_io_next_reg_24 *);
  ScalarSignal (N.to_nat 868%N) 32 (* specCore_io_next_reg_25 *);
  ScalarSignal (N.to_nat 869%N) 32 (* specCore_io_next_reg_26 *);
  ScalarSignal (N.to_nat 870%N) 32 (* specCore_io_next_reg_27 *);
  ScalarSignal (N.to_nat 871%N) 32 (* specCore_io_next_reg_28 *);
  ScalarSignal (N.to_nat 872%N) 32 (* specCore_io_next_reg_29 *);
  ScalarSignal (N.to_nat 873%N) 32 (* specCore_io_next_reg_30 *);
  ScalarSignal (N.to_nat 874%N) 32 (* specCore_io_next_reg_31 *);
  ScalarSignal (N.to_nat 875%N) 2 (* specCore_io_next_privilege_mode *);
  ScalarSignal (N.to_nat 876%N) 32 (* specCore_io_next_privilege_csr_mvendorid *);
  ScalarSignal (N.to_nat 877%N) 32 (* specCore_io_next_privilege_csr_marchid *);
  ScalarSignal (N.to_nat 878%N) 32 (* specCore_io_next_privilege_csr_mimpid *);
  ScalarSignal (N.to_nat 879%N) 32 (* specCore_io_next_privilege_csr_mhartid *);
  ScalarSignal (N.to_nat 880%N) 32 (* specCore_io_next_privilege_csr_mstatus *);
  ScalarSignal (N.to_nat 881%N) 32 (* specCore_io_next_privilege_csr_misa *);
  ScalarSignal (N.to_nat 882%N) 32 (* specCore_io_next_privilege_csr_medeleg *);
  ScalarSignal (N.to_nat 883%N) 32 (* specCore_io_next_privilege_csr_mideleg *);
  ScalarSignal (N.to_nat 884%N) 32 (* specCore_io_next_privilege_csr_mie *);
  ScalarSignal (N.to_nat 885%N) 32 (* specCore_io_next_privilege_csr_mtvec *);
  ScalarSignal (N.to_nat 886%N) 32 (* specCore_io_next_privilege_csr_mcounteren *);
  ScalarSignal (N.to_nat 887%N) 32 (* specCore_io_next_privilege_csr_mscratch *);
  ScalarSignal (N.to_nat 888%N) 32 (* specCore_io_next_privilege_csr_mepc *);
  ScalarSignal (N.to_nat 889%N) 32 (* specCore_io_next_privilege_csr_mcause *);
  ScalarSignal (N.to_nat 890%N) 32 (* specCore_io_next_privilege_csr_mip *);
  ScalarSignal (N.to_nat 891%N) 32 (* specCore_io_next_privilege_csr_mtval *);
  ScalarSignal (N.to_nat 892%N) 32 (* specCore_io_next_privilege_csr_pmpcfg_0 *);
  ScalarSignal (N.to_nat 893%N) 32 (* specCore_io_next_privilege_csr_pmpcfg_1 *);
  ScalarSignal (N.to_nat 894%N) 32 (* specCore_io_next_privilege_csr_pmpcfg_2 *);
  ScalarSignal (N.to_nat 895%N) 32 (* specCore_io_next_privilege_csr_pmpcfg_3 *)
].

Definition settled_signals_7 : list SignalShape := [
  ScalarSignal (N.to_nat 896%N) 32 (* specCore_io_next_privilege_csr_pmpaddr_0 *);
  ScalarSignal (N.to_nat 897%N) 32 (* specCore_io_next_privilege_csr_pmpaddr_1 *);
  ScalarSignal (N.to_nat 898%N) 32 (* specCore_io_next_privilege_csr_pmpaddr_2 *);
  ScalarSignal (N.to_nat 899%N) 32 (* specCore_io_next_privilege_csr_pmpaddr_3 *);
  ScalarSignal (N.to_nat 900%N) 32 (* specCore_io_next_privilege_csr_stvec *);
  ScalarSignal (N.to_nat 901%N) 32 (* specCore_io_next_privilege_csr_scounteren *);
  ScalarSignal (N.to_nat 902%N) 32 (* specCore_io_next_privilege_csr_sscratch *);
  ScalarSignal (N.to_nat 903%N) 32 (* specCore_io_next_privilege_csr_sepc *);
  ScalarSignal (N.to_nat 904%N) 32 (* specCore_io_next_privilege_csr_scause *);
  ScalarSignal (N.to_nat 905%N) 32 (* specCore_io_next_privilege_csr_stval *);
  ScalarSignal (N.to_nat 906%N) 32 (* specCore_io_next_privilege_csr_satp *);
  ScalarSignal (N.to_nat 907%N) 1 (* specCore_io_commit_exception *);
  ScalarSignal (N.to_nat 908%N) 1 (* specCore_io_commit_readRs1 *);
  ScalarSignal (N.to_nat 909%N) 5 (* specCore_io_commit_rs1Addr *);
  ScalarSignal (N.to_nat 910%N) 1 (* specCore_io_commit_readRs2 *);
  ScalarSignal (N.to_nat 911%N) 5 (* specCore_io_commit_rs2Addr *);
  ScalarSignal (N.to_nat 912%N) 5 (* specCore_io_commit_rdAddr *);
  ScalarSignal (N.to_nat 913%N) 32 (* specCore_io_commit_rdData *);
  ScalarSignal (N.to_nat 914%N) 1 (* checkInst_complete *);
  ScalarSignal (N.to_nat 915%N) 1 (* _checkInst_T *);
  ScalarSignal (N.to_nat 916%N) 1 (* _checkInst_T_4 *);
  ScalarSignal (N.to_nat 917%N) 1 (* _checkInst_T_20 *);
  ScalarSignal (N.to_nat 918%N) 1 (* _checkInst_T_28 *);
  ScalarSignal (N.to_nat 919%N) 1 (* _checkInst_T_44 *);
  ScalarSignal (N.to_nat 920%N) 1 (* _checkInst_T_52 *);
  ScalarSignal (N.to_nat 921%N) 16 (* _checkInst_T_68 *);
  ScalarSignal (N.to_nat 922%N) 32 (* _GEN_1 *);
  ScalarSignal (N.to_nat 923%N) 32 (* _GEN_2 *);
  ScalarSignal (N.to_nat 924%N) 32 (* _GEN_3 *);
  ScalarSignal (N.to_nat 925%N) 32 (* _GEN_4 *);
  ScalarSignal (N.to_nat 926%N) 32 (* _GEN_5 *);
  ScalarSignal (N.to_nat 927%N) 32 (* _GEN_6 *);
  ScalarSignal (N.to_nat 928%N) 32 (* _GEN_7 *);
  ScalarSignal (N.to_nat 929%N) 32 (* _GEN_8 *);
  ScalarSignal (N.to_nat 930%N) 32 (* _GEN_9 *);
  ScalarSignal (N.to_nat 931%N) 32 (* _GEN_10 *);
  ScalarSignal (N.to_nat 932%N) 32 (* _GEN_11 *);
  ScalarSignal (N.to_nat 933%N) 32 (* _GEN_12 *);
  ScalarSignal (N.to_nat 934%N) 32 (* _GEN_13 *);
  ScalarSignal (N.to_nat 935%N) 32 (* _GEN_14 *);
  ScalarSignal (N.to_nat 936%N) 32 (* _GEN_15 *);
  ScalarSignal (N.to_nat 937%N) 32 (* _GEN_16 *);
  ScalarSignal (N.to_nat 938%N) 32 (* _GEN_17 *);
  ScalarSignal (N.to_nat 939%N) 32 (* _GEN_18 *);
  ScalarSignal (N.to_nat 940%N) 32 (* _GEN_19 *);
  ScalarSignal (N.to_nat 941%N) 32 (* _GEN_20 *);
  ScalarSignal (N.to_nat 942%N) 32 (* _GEN_21 *);
  ScalarSignal (N.to_nat 943%N) 32 (* _GEN_22 *);
  ScalarSignal (N.to_nat 944%N) 32 (* _GEN_23 *);
  ScalarSignal (N.to_nat 945%N) 32 (* _GEN_24 *);
  ScalarSignal (N.to_nat 946%N) 32 (* _GEN_25 *);
  ScalarSignal (N.to_nat 947%N) 32 (* _GEN_26 *);
  ScalarSignal (N.to_nat 948%N) 32 (* _GEN_27 *);
  ScalarSignal (N.to_nat 949%N) 32 (* _GEN_28 *);
  ScalarSignal (N.to_nat 950%N) 32 (* _GEN_29 *);
  ScalarSignal (N.to_nat 951%N) 32 (* _GEN_30 *);
  ScalarSignal (N.to_nat 952%N) 32 (* _GEN_31 *);
  ScalarSignal (N.to_nat 953%N) 32 (* _GEN_33 *);
  ScalarSignal (N.to_nat 954%N) 32 (* _GEN_34 *);
  ScalarSignal (N.to_nat 955%N) 32 (* _GEN_35 *);
  ScalarSignal (N.to_nat 956%N) 32 (* _GEN_36 *);
  ScalarSignal (N.to_nat 957%N) 32 (* _GEN_37 *);
  ScalarSignal (N.to_nat 958%N) 32 (* _GEN_38 *);
  ScalarSignal (N.to_nat 959%N) 32 (* _GEN_39 *);
  ScalarSignal (N.to_nat 960%N) 32 (* _GEN_40 *);
  ScalarSignal (N.to_nat 961%N) 32 (* _GEN_41 *);
  ScalarSignal (N.to_nat 962%N) 32 (* _GEN_42 *);
  ScalarSignal (N.to_nat 963%N) 32 (* _GEN_43 *);
  ScalarSignal (N.to_nat 964%N) 32 (* _GEN_44 *);
  ScalarSignal (N.to_nat 965%N) 32 (* _GEN_45 *);
  ScalarSignal (N.to_nat 966%N) 32 (* _GEN_46 *);
  ScalarSignal (N.to_nat 967%N) 32 (* _GEN_47 *);
  ScalarSignal (N.to_nat 968%N) 32 (* _GEN_48 *);
  ScalarSignal (N.to_nat 969%N) 32 (* _GEN_49 *);
  ScalarSignal (N.to_nat 970%N) 32 (* _GEN_50 *);
  ScalarSignal (N.to_nat 971%N) 32 (* _GEN_51 *);
  ScalarSignal (N.to_nat 972%N) 32 (* _GEN_52 *);
  ScalarSignal (N.to_nat 973%N) 32 (* _GEN_53 *);
  ScalarSignal (N.to_nat 974%N) 32 (* _GEN_54 *);
  ScalarSignal (N.to_nat 975%N) 32 (* _GEN_55 *);
  ScalarSignal (N.to_nat 976%N) 32 (* _GEN_56 *);
  ScalarSignal (N.to_nat 977%N) 32 (* _GEN_57 *);
  ScalarSignal (N.to_nat 978%N) 32 (* _GEN_58 *);
  ScalarSignal (N.to_nat 979%N) 32 (* _GEN_59 *);
  ScalarSignal (N.to_nat 980%N) 32 (* _GEN_60 *);
  ScalarSignal (N.to_nat 981%N) 32 (* _GEN_61 *);
  ScalarSignal (N.to_nat 982%N) 32 (* _GEN_62 *);
  ScalarSignal (N.to_nat 983%N) 32 (* _GEN_63 *);
  ScalarSignal (N.to_nat 984%N) 32 (* _GEN_65 *);
  ScalarSignal (N.to_nat 985%N) 32 (* _GEN_66 *);
  ScalarSignal (N.to_nat 986%N) 32 (* _GEN_67 *);
  ScalarSignal (N.to_nat 987%N) 32 (* _GEN_68 *);
  ScalarSignal (N.to_nat 988%N) 32 (* _GEN_69 *);
  ScalarSignal (N.to_nat 989%N) 32 (* _GEN_70 *);
  ScalarSignal (N.to_nat 990%N) 32 (* _GEN_71 *);
  ScalarSignal (N.to_nat 991%N) 32 (* _GEN_72 *);
  ScalarSignal (N.to_nat 992%N) 32 (* _GEN_73 *);
  ScalarSignal (N.to_nat 993%N) 32 (* _GEN_74 *);
  ScalarSignal (N.to_nat 994%N) 32 (* _GEN_75 *);
  ScalarSignal (N.to_nat 995%N) 32 (* _GEN_76 *);
  ScalarSignal (N.to_nat 996%N) 32 (* _GEN_77 *);
  ScalarSignal (N.to_nat 997%N) 32 (* _GEN_78 *);
  ScalarSignal (N.to_nat 998%N) 32 (* _GEN_79 *);
  ScalarSignal (N.to_nat 999%N) 32 (* _GEN_80 *);
  ScalarSignal (N.to_nat 1000%N) 32 (* _GEN_81 *);
  ScalarSignal (N.to_nat 1001%N) 32 (* _GEN_82 *);
  ScalarSignal (N.to_nat 1002%N) 32 (* _GEN_83 *);
  ScalarSignal (N.to_nat 1003%N) 32 (* _GEN_84 *);
  ScalarSignal (N.to_nat 1004%N) 32 (* _GEN_85 *);
  ScalarSignal (N.to_nat 1005%N) 32 (* _GEN_86 *);
  ScalarSignal (N.to_nat 1006%N) 32 (* _GEN_87 *);
  ScalarSignal (N.to_nat 1007%N) 32 (* _GEN_88 *);
  ScalarSignal (N.to_nat 1008%N) 32 (* _GEN_89 *);
  ScalarSignal (N.to_nat 1009%N) 32 (* _GEN_90 *);
  ScalarSignal (N.to_nat 1010%N) 32 (* _GEN_91 *);
  ScalarSignal (N.to_nat 1011%N) 32 (* _GEN_92 *);
  ScalarSignal (N.to_nat 1012%N) 32 (* _GEN_93 *);
  ScalarSignal (N.to_nat 1013%N) 32 (* _GEN_94 *);
  ScalarSignal (N.to_nat 1014%N) 32 (* _GEN_95 *);
  ScalarSignal (N.to_nat 1015%N) 64 (* _storeDataMask_T_1 *);
  ScalarSignal (N.to_nat 1016%N) 64 (* _storeDataMask_T_3 *);
  ScalarSignal (N.to_nat 1017%N) 64 (* _storeDataMask_T_5 *);
  ScalarSignal (N.to_nat 1018%N) 7 (* _GEN_160 *);
  ScalarSignal (N.to_nat 1019%N) 64 (* storeDataMask *);
  ScalarSignal (N.to_nat 1020%N) 32 (* _T_24 *);
  ScalarSignal (N.to_nat 1021%N) 64 (* _GEN_161 *);
  ScalarSignal (N.to_nat 1022%N) 64 (* _T_25 *);
  ScalarSignal (N.to_nat 1023%N) 1 (* _T_183 *)
].

Definition settled_signals_8 : list SignalShape := [
  ScalarSignal (N.to_nat 1024%N) 1 (* _T_192 *);
  ScalarSignal (N.to_nat 1025%N) 1 (* _T_202 *);
  ScalarSignal (N.to_nat 1026%N) 1 (* _T_203 *);
  ScalarSignal (N.to_nat 1027%N) 1 (* dutWrite *);
  ScalarSignal (N.to_nat 1028%N) 1 (* specWrite *);
  ScalarSignal (N.to_nat 1029%N) 32 (* _GEN_128 *);
  ScalarSignal (N.to_nat 1030%N) 32 (* _GEN_129 *);
  ScalarSignal (N.to_nat 1031%N) 32 (* _GEN_130 *);
  ScalarSignal (N.to_nat 1032%N) 32 (* _GEN_131 *);
  ScalarSignal (N.to_nat 1033%N) 32 (* _GEN_132 *);
  ScalarSignal (N.to_nat 1034%N) 32 (* _GEN_133 *);
  ScalarSignal (N.to_nat 1035%N) 32 (* _GEN_134 *);
  ScalarSignal (N.to_nat 1036%N) 32 (* _GEN_135 *);
  ScalarSignal (N.to_nat 1037%N) 32 (* _GEN_136 *);
  ScalarSignal (N.to_nat 1038%N) 32 (* _GEN_137 *);
  ScalarSignal (N.to_nat 1039%N) 32 (* _GEN_138 *);
  ScalarSignal (N.to_nat 1040%N) 32 (* _GEN_139 *);
  ScalarSignal (N.to_nat 1041%N) 32 (* _GEN_140 *);
  ScalarSignal (N.to_nat 1042%N) 32 (* _GEN_141 *);
  ScalarSignal (N.to_nat 1043%N) 32 (* _GEN_142 *);
  ScalarSignal (N.to_nat 1044%N) 32 (* _GEN_143 *);
  ScalarSignal (N.to_nat 1045%N) 32 (* _GEN_144 *);
  ScalarSignal (N.to_nat 1046%N) 32 (* _GEN_145 *);
  ScalarSignal (N.to_nat 1047%N) 32 (* _GEN_146 *);
  ScalarSignal (N.to_nat 1048%N) 32 (* _GEN_147 *);
  ScalarSignal (N.to_nat 1049%N) 32 (* _GEN_148 *);
  ScalarSignal (N.to_nat 1050%N) 32 (* _GEN_149 *);
  ScalarSignal (N.to_nat 1051%N) 32 (* _GEN_150 *);
  ScalarSignal (N.to_nat 1052%N) 32 (* _GEN_151 *);
  ScalarSignal (N.to_nat 1053%N) 32 (* _GEN_152 *);
  ScalarSignal (N.to_nat 1054%N) 32 (* _GEN_153 *);
  ScalarSignal (N.to_nat 1055%N) 32 (* _GEN_154 *);
  ScalarSignal (N.to_nat 1056%N) 32 (* _GEN_155 *);
  ScalarSignal (N.to_nat 1057%N) 32 (* _GEN_156 *);
  ScalarSignal (N.to_nat 1058%N) 32 (* _GEN_157 *);
  ScalarSignal (N.to_nat 1059%N) 32 (* _GEN_158 *);
  ScalarSignal (N.to_nat 1060%N) 32 (* _GEN_159 *);
  ScalarSignal (N.to_nat 1061%N) 1 (* _GEN_162 *);
  ScalarSignal (N.to_nat 1062%N) 1 (* _GEN_164 *);
  ScalarSignal (N.to_nat 1063%N) 1 (* _GEN_166 *);
  ScalarSignal (N.to_nat 1064%N) 1 (* _GEN_168 *);
  ScalarSignal (N.to_nat 1065%N) 1 (* _GEN_170 *);
  ScalarSignal (N.to_nat 1066%N) 1 (* _GEN_172 *);
  ScalarSignal (N.to_nat 1067%N) 1 (* _GEN_178 *);
  ScalarSignal (N.to_nat 1068%N) 1 (* _GEN_179 *);
  ScalarSignal (N.to_nat 1069%N) 1 (* _GEN_189 *);
  ScalarSignal (N.to_nat 1070%N) 1 (* _GEN_190 *);
  ScalarSignal (N.to_nat 1071%N) 1 (* _GEN_195 *);
  ScalarSignal (N.to_nat 1072%N) 1 (* _GEN_196 *);
  ScalarSignal (N.to_nat 1073%N) 1 (* _GEN_242 *);
  ScalarSignal (N.to_nat 1074%N) 1 (* _GEN_250 *);
  ScalarSignal (N.to_nat 1075%N) 1 (* _GEN_262 *);
  ScalarSignal (N.to_nat 1076%N) 1 (* _GEN_263 *)
].

Definition settled_signals : list SignalShape := List.concat [
  settled_signals_0;
  settled_signals_1;
  settled_signals_2;
  settled_signals_3;
  settled_signals_4;
  settled_signals_5;
  settled_signals_6;
  settled_signals_7;
  settled_signals_8
].

Definition inputs_defined (state : State) := signals_defined false input_signals state.

Definition partial_inputs_defined (state : State) := signals_defined true input_signals state.

Definition registers_defined (state : State) := signals_defined false register_signals state && (match sfind (N.to_nat 1077%N) state with Sret child => RiscvTrans_Verification.registers_defined child | _ => false end).

Definition settled_defined (state : State) := signals_defined false settled_signals state.

Inductive Inputs : Set := WrapInputs (state : State).
#[local] Instance structured_Inputs : StructuredState Inputs := {| from_state := fun s => if partial_inputs_defined s then Sret (WrapInputs (hfilter generated_inputs s)) else Fail TrsNotSupported; to_state := fun s => match s with WrapInputs v => v end |}.

Inductive Flops : Set := WrapFlops (state : State).
#[local] Instance structured_Flops : StructuredState Flops := {| from_state := fun s => if registers_defined s then Sret (WrapFlops (hfilter generated_registers s)) else Fail TrsNotSupported; to_state := fun s => match s with WrapFlops v => v end |}.

Record Children := { module_1 : RiscvTrans_Verification.Implementation }.

Definition child_transitions (children : Children) : MTrss := fmapMerge (fmapSingle 1%nat (RiscvTrans_Verification.implementation_transition (module_1 children))) (fmapEmpty).

Record Implementation := { implementation_children : Children; implementation_certificate : MTrsOf generated_module fmapEmpty (child_transitions implementation_children) Inputs Flops }.

Definition implementation_transition (implementation : Implementation) := mtrsof_mtrs (implementation_certificate implementation).

Definition generated_evaluator (children : Children) := trsVModuleDecl_IFF generated_decls fmapEmpty HMapEmpty (child_transitions children) generated_module.

Definition generated_cycle (children : Children) (inputs registers : State) (snapshot : IFF) := LFP (hupds (hfilter generated_inputs inputs) (hfilter generated_registers registers), HMapEmpty) (generated_evaluator children) snapshot.

Record Sample := { sample_state : IFF; sample_child_1077 : RiscvTrans_Verification.Sample }.

Local Notation "'sv_connections' pcs" := pcs (in custom ce_top at level 100, pcs custom ce_portconn at level 97).

Definition connections_1077 := #[ sv_connections .io_valid(sv_ref w_specCore_io_valid), .io_irqLines(sv_ref w_specCore_io_irqLines), .io_iFetchpc(sv_ref w_specCore_io_iFetchpc), .io_fetch_0_valid(sv_ref w_specCore_io_fetch_0_valid), .io_fetch_0_addr(sv_ref w_specCore_io_fetch_0_addr), .io_fetch_0_data(sv_ref w_specCore_io_fetch_0_data), .io_fetch_0_fault(sv_ref w_specCore_io_fetch_0_fault), .io_fetch_1_valid(sv_ref w_specCore_io_fetch_1_valid), .io_fetch_1_addr(sv_ref w_specCore_io_fetch_1_addr), .io_fetch_1_data(sv_ref w_specCore_io_fetch_1_data), .io_fetch_1_fault(sv_ref w_specCore_io_fetch_1_fault), .io_fetchValid(sv_ref w_specCore_io_fetchValid), .io_event_intrNO(sv_ref w_specCore_io_event_intrNO), .io_mem_read_valid(sv_ref w_specCore_io_mem_read_valid), .io_mem_read_addr(sv_ref w_specCore_io_mem_read_addr), .io_mem_read_memWidth(sv_ref w_specCore_io_mem_read_memWidth), .io_mem_read_data(sv_ref w_specCore_io_mem_read_data), .io_mem_write_valid(sv_ref w_specCore_io_mem_write_valid), .io_mem_write_addr(sv_ref w_specCore_io_mem_write_addr), .io_mem_write_memWidth(sv_ref w_specCore_io_mem_write_memWidth), .io_mem_write_data(sv_ref w_specCore_io_mem_write_data), .io_fence_order(sv_ref w_specCore_io_fence_order), .io_fence_instruction(sv_ref w_specCore_io_fence_instruction), .io_fence_translation(sv_ref w_specCore_io_fence_translation), .io_fence_allVA(sv_ref w_specCore_io_fence_allVA), .io_fence_allASID(sv_ref w_specCore_io_fence_allASID), .io_fence_vpn(sv_ref w_specCore_io_fence_vpn), .io_fence_asid(sv_ref w_specCore_io_fence_asid), .io_tlb_Anotherread_1_valid(sv_ref w_specCore_io_tlb_Anotherread_1_valid), .io_tlb_Anotherread_1_addr(sv_ref w_specCore_io_tlb_Anotherread_1_addr), .io_tlb_Anotherread_1_data(sv_ref w_specCore_io_tlb_Anotherread_1_data), .io_tlb_Anotherread_2_valid(sv_ref w_specCore_io_tlb_Anotherread_2_valid), .io_tlb_Anotherread_2_addr(sv_ref w_specCore_io_tlb_Anotherread_2_addr), .io_tlb_Anotherread_2_data(sv_ref w_specCore_io_tlb_Anotherread_2_data), .io_tlb_Anotherread_4_valid(sv_ref w_specCore_io_tlb_Anotherread_4_valid), .io_tlb_Anotherread_4_addr(sv_ref w_specCore_io_tlb_Anotherread_4_addr), .io_tlb_Anotherread_4_data(sv_ref w_specCore_io_tlb_Anotherread_4_data), .io_tlb_Anotherread_5_valid(sv_ref w_specCore_io_tlb_Anotherread_5_valid), .io_tlb_Anotherread_5_addr(sv_ref w_specCore_io_tlb_Anotherread_5_addr), .io_tlb_Anotherread_5_data(sv_ref w_specCore_io_tlb_Anotherread_5_data), .io_now_pc(sv_ref w_specCore_io_now_pc), .io_now_reg_1(sv_ref w_specCore_io_now_reg_1), .io_now_reg_2(sv_ref w_specCore_io_now_reg_2), .io_now_reg_3(sv_ref w_specCore_io_now_reg_3), .io_now_reg_4(sv_ref w_specCore_io_now_reg_4), .io_now_reg_5(sv_ref w_specCore_io_now_reg_5), .io_now_reg_6(sv_ref w_specCore_io_now_reg_6), .io_now_reg_7(sv_ref w_specCore_io_now_reg_7), .io_now_reg_8(sv_ref w_specCore_io_now_reg_8), .io_now_reg_9(sv_ref w_specCore_io_now_reg_9), .io_now_reg_10(sv_ref w_specCore_io_now_reg_10), .io_now_reg_11(sv_ref w_specCore_io_now_reg_11), .io_now_reg_12(sv_ref w_specCore_io_now_reg_12), .io_now_reg_13(sv_ref w_specCore_io_now_reg_13), .io_now_reg_14(sv_ref w_specCore_io_now_reg_14), .io_now_reg_15(sv_ref w_specCore_io_now_reg_15), .io_now_reg_16(sv_ref w_specCore_io_now_reg_16), .io_now_reg_17(sv_ref w_specCore_io_now_reg_17), .io_now_reg_18(sv_ref w_specCore_io_now_reg_18), .io_now_reg_19(sv_ref w_specCore_io_now_reg_19), .io_now_reg_20(sv_ref w_specCore_io_now_reg_20), .io_now_reg_21(sv_ref w_specCore_io_now_reg_21), .io_now_reg_22(sv_ref w_specCore_io_now_reg_22), .io_now_reg_23(sv_ref w_specCore_io_now_reg_23), .io_now_reg_24(sv_ref w_specCore_io_now_reg_24), .io_now_reg_25(sv_ref w_specCore_io_now_reg_25), .io_now_reg_26(sv_ref w_specCore_io_now_reg_26), .io_now_reg_27(sv_ref w_specCore_io_now_reg_27), .io_now_reg_28(sv_ref w_specCore_io_now_reg_28), .io_now_reg_29(sv_ref w_specCore_io_now_reg_29), .io_now_reg_30(sv_ref w_specCore_io_now_reg_30), .io_now_reg_31(sv_ref w_specCore_io_now_reg_31), .io_now_privilege_mode(sv_ref w_specCore_io_now_privilege_mode), .io_now_privilege_csr_mvendorid(sv_ref w_specCore_io_now_privilege_csr_mvendorid), .io_now_privilege_csr_marchid(sv_ref w_specCore_io_now_privilege_csr_marchid), .io_now_privilege_csr_mimpid(sv_ref w_specCore_io_now_privilege_csr_mimpid), .io_now_privilege_csr_mhartid(sv_ref w_specCore_io_now_privilege_csr_mhartid), .io_now_privilege_csr_mconfigptr(sv_ref w_specCore_io_now_privilege_csr_mconfigptr), .io_now_privilege_csr_mstatus(sv_ref w_specCore_io_now_privilege_csr_mstatus), .io_now_privilege_csr_misa(sv_ref w_specCore_io_now_privilege_csr_misa), .io_now_privilege_csr_medeleg(sv_ref w_specCore_io_now_privilege_csr_medeleg), .io_now_privilege_csr_mideleg(sv_ref w_specCore_io_now_privilege_csr_mideleg), .io_now_privilege_csr_mie(sv_ref w_specCore_io_now_privilege_csr_mie), .io_now_privilege_csr_mtvec(sv_ref w_specCore_io_now_privilege_csr_mtvec), .io_now_privilege_csr_mcounteren(sv_ref w_specCore_io_now_privilege_csr_mcounteren), .io_now_privilege_csr_mstatush(sv_ref w_specCore_io_now_privilege_csr_mstatush), .io_now_privilege_csr_mscratch(sv_ref w_specCore_io_now_privilege_csr_mscratch), .io_now_privilege_csr_mepc(sv_ref w_specCore_io_now_privilege_csr_mepc), .io_now_privilege_csr_mcause(sv_ref w_specCore_io_now_privilege_csr_mcause), .io_now_privilege_csr_mip(sv_ref w_specCore_io_now_privilege_csr_mip), .io_now_privilege_csr_mtval(sv_ref w_specCore_io_now_privilege_csr_mtval), .io_now_privilege_csr_menvcfg(sv_ref w_specCore_io_now_privilege_csr_menvcfg), .io_now_privilege_csr_menvcfgh(sv_ref w_specCore_io_now_privilege_csr_menvcfgh), .io_now_privilege_csr_mseccfg(sv_ref w_specCore_io_now_privilege_csr_mseccfg), .io_now_privilege_csr_mseccfgh(sv_ref w_specCore_io_now_privilege_csr_mseccfgh), .io_now_privilege_csr_pmpcfg_0(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_0), .io_now_privilege_csr_pmpcfg_1(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_1), .io_now_privilege_csr_pmpcfg_2(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_2), .io_now_privilege_csr_pmpcfg_3(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_3), .io_now_privilege_csr_pmpcfg_4(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_4), .io_now_privilege_csr_pmpcfg_5(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_5), .io_now_privilege_csr_pmpcfg_6(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_6), .io_now_privilege_csr_pmpcfg_7(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_7), .io_now_privilege_csr_pmpcfg_8(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_8), .io_now_privilege_csr_pmpcfg_9(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_9), .io_now_privilege_csr_pmpcfg_10(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_10), .io_now_privilege_csr_pmpcfg_11(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_11), .io_now_privilege_csr_pmpcfg_12(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_12), .io_now_privilege_csr_pmpcfg_13(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_13), .io_now_privilege_csr_pmpcfg_14(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_14), .io_now_privilege_csr_pmpcfg_15(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_15), .io_now_privilege_csr_pmpaddr_0(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_0), .io_now_privilege_csr_pmpaddr_1(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_1), .io_now_privilege_csr_pmpaddr_2(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_2), .io_now_privilege_csr_pmpaddr_3(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_3), .io_now_privilege_csr_pmpaddr_4(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_4), .io_now_privilege_csr_pmpaddr_5(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_5), .io_now_privilege_csr_pmpaddr_6(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_6), .io_now_privilege_csr_pmpaddr_7(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_7), .io_now_privilege_csr_pmpaddr_8(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_8), .io_now_privilege_csr_pmpaddr_9(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_9), .io_now_privilege_csr_pmpaddr_10(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_10), .io_now_privilege_csr_pmpaddr_11(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_11), .io_now_privilege_csr_pmpaddr_12(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_12), .io_now_privilege_csr_pmpaddr_13(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_13), .io_now_privilege_csr_pmpaddr_14(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_14), .io_now_privilege_csr_pmpaddr_15(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_15), .io_now_privilege_csr_pmpaddr_16(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_16), .io_now_privilege_csr_pmpaddr_17(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_17), .io_now_privilege_csr_pmpaddr_18(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_18), .io_now_privilege_csr_pmpaddr_19(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_19), .io_now_privilege_csr_pmpaddr_20(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_20), .io_now_privilege_csr_pmpaddr_21(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_21), .io_now_privilege_csr_pmpaddr_22(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_22), .io_now_privilege_csr_pmpaddr_23(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_23), .io_now_privilege_csr_pmpaddr_24(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_24), .io_now_privilege_csr_pmpaddr_25(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_25), .io_now_privilege_csr_pmpaddr_26(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_26), .io_now_privilege_csr_pmpaddr_27(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_27), .io_now_privilege_csr_pmpaddr_28(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_28), .io_now_privilege_csr_pmpaddr_29(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_29), .io_now_privilege_csr_pmpaddr_30(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_30), .io_now_privilege_csr_pmpaddr_31(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_31), .io_now_privilege_csr_pmpaddr_32(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_32), .io_now_privilege_csr_pmpaddr_33(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_33), .io_now_privilege_csr_pmpaddr_34(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_34), .io_now_privilege_csr_pmpaddr_35(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_35), .io_now_privilege_csr_pmpaddr_36(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_36), .io_now_privilege_csr_pmpaddr_37(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_37), .io_now_privilege_csr_pmpaddr_38(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_38), .io_now_privilege_csr_pmpaddr_39(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_39), .io_now_privilege_csr_pmpaddr_40(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_40), .io_now_privilege_csr_pmpaddr_41(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_41), .io_now_privilege_csr_pmpaddr_42(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_42), .io_now_privilege_csr_pmpaddr_43(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_43), .io_now_privilege_csr_pmpaddr_44(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_44), .io_now_privilege_csr_pmpaddr_45(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_45), .io_now_privilege_csr_pmpaddr_46(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_46), .io_now_privilege_csr_pmpaddr_47(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_47), .io_now_privilege_csr_pmpaddr_48(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_48), .io_now_privilege_csr_pmpaddr_49(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_49), .io_now_privilege_csr_pmpaddr_50(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_50), .io_now_privilege_csr_pmpaddr_51(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_51), .io_now_privilege_csr_pmpaddr_52(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_52), .io_now_privilege_csr_pmpaddr_53(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_53), .io_now_privilege_csr_pmpaddr_54(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_54), .io_now_privilege_csr_pmpaddr_55(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_55), .io_now_privilege_csr_pmpaddr_56(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_56), .io_now_privilege_csr_pmpaddr_57(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_57), .io_now_privilege_csr_pmpaddr_58(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_58), .io_now_privilege_csr_pmpaddr_59(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_59), .io_now_privilege_csr_pmpaddr_60(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_60), .io_now_privilege_csr_pmpaddr_61(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_61), .io_now_privilege_csr_pmpaddr_62(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_62), .io_now_privilege_csr_pmpaddr_63(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_63), .io_now_privilege_csr_mcycle(sv_ref w_specCore_io_now_privilege_csr_mcycle), .io_now_privilege_csr_minstret(sv_ref w_specCore_io_now_privilege_csr_minstret), .io_now_privilege_csr_mhpmcounter_0(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_0), .io_now_privilege_csr_mhpmcounter_1(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_1), .io_now_privilege_csr_mhpmcounter_2(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_2), .io_now_privilege_csr_mhpmcounter_3(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_3), .io_now_privilege_csr_mhpmcounter_4(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_4), .io_now_privilege_csr_mhpmcounter_5(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_5), .io_now_privilege_csr_mhpmcounter_6(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_6), .io_now_privilege_csr_mhpmcounter_7(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_7), .io_now_privilege_csr_mhpmcounter_8(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_8), .io_now_privilege_csr_mhpmcounter_9(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_9), .io_now_privilege_csr_mhpmcounter_10(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_10), .io_now_privilege_csr_mhpmcounter_11(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_11), .io_now_privilege_csr_mhpmcounter_12(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_12), .io_now_privilege_csr_mhpmcounter_13(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_13), .io_now_privilege_csr_mhpmcounter_14(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_14), .io_now_privilege_csr_mhpmcounter_15(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_15), .io_now_privilege_csr_mhpmcounter_16(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_16), .io_now_privilege_csr_mhpmcounter_17(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_17), .io_now_privilege_csr_mhpmcounter_18(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_18), .io_now_privilege_csr_mhpmcounter_19(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_19), .io_now_privilege_csr_mhpmcounter_20(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_20), .io_now_privilege_csr_mhpmcounter_21(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_21), .io_now_privilege_csr_mhpmcounter_22(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_22), .io_now_privilege_csr_mhpmcounter_23(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_23), .io_now_privilege_csr_mhpmcounter_24(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_24), .io_now_privilege_csr_mhpmcounter_25(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_25), .io_now_privilege_csr_mhpmcounter_26(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_26), .io_now_privilege_csr_mhpmcounter_27(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_27), .io_now_privilege_csr_mhpmcounter_28(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_28), .io_now_privilege_csr_mcycleh(sv_ref w_specCore_io_now_privilege_csr_mcycleh), .io_now_privilege_csr_minstreth(sv_ref w_specCore_io_now_privilege_csr_minstreth), .io_now_privilege_csr_mhpmcounterh_0(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_0), .io_now_privilege_csr_mhpmcounterh_1(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_1), .io_now_privilege_csr_mhpmcounterh_2(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_2), .io_now_privilege_csr_mhpmcounterh_3(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_3), .io_now_privilege_csr_mhpmcounterh_4(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_4), .io_now_privilege_csr_mhpmcounterh_5(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_5), .io_now_privilege_csr_mhpmcounterh_6(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_6), .io_now_privilege_csr_mhpmcounterh_7(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_7), .io_now_privilege_csr_mhpmcounterh_8(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_8), .io_now_privilege_csr_mhpmcounterh_9(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_9), .io_now_privilege_csr_mhpmcounterh_10(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_10), .io_now_privilege_csr_mhpmcounterh_11(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_11), .io_now_privilege_csr_mhpmcounterh_12(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_12), .io_now_privilege_csr_mhpmcounterh_13(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_13), .io_now_privilege_csr_mhpmcounterh_14(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_14), .io_now_privilege_csr_mhpmcounterh_15(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_15), .io_now_privilege_csr_mhpmcounterh_16(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_16), .io_now_privilege_csr_mhpmcounterh_17(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_17), .io_now_privilege_csr_mhpmcounterh_18(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_18), .io_now_privilege_csr_mhpmcounterh_19(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_19), .io_now_privilege_csr_mhpmcounterh_20(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_20), .io_now_privilege_csr_mhpmcounterh_21(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_21), .io_now_privilege_csr_mhpmcounterh_22(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_22), .io_now_privilege_csr_mhpmcounterh_23(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_23), .io_now_privilege_csr_mhpmcounterh_24(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_24), .io_now_privilege_csr_mhpmcounterh_25(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_25), .io_now_privilege_csr_mhpmcounterh_26(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_26), .io_now_privilege_csr_mhpmcounterh_27(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_27), .io_now_privilege_csr_mhpmcounterh_28(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_28), .io_now_privilege_csr_mcountinhibit(sv_ref w_specCore_io_now_privilege_csr_mcountinhibit), .io_now_privilege_csr_mhpmevent_0(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_0), .io_now_privilege_csr_mhpmevent_1(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_1), .io_now_privilege_csr_mhpmevent_2(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_2), .io_now_privilege_csr_mhpmevent_3(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_3), .io_now_privilege_csr_mhpmevent_4(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_4), .io_now_privilege_csr_mhpmevent_5(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_5), .io_now_privilege_csr_mhpmevent_6(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_6), .io_now_privilege_csr_mhpmevent_7(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_7), .io_now_privilege_csr_mhpmevent_8(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_8), .io_now_privilege_csr_mhpmevent_9(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_9), .io_now_privilege_csr_mhpmevent_10(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_10), .io_now_privilege_csr_mhpmevent_11(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_11), .io_now_privilege_csr_mhpmevent_12(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_12), .io_now_privilege_csr_mhpmevent_13(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_13), .io_now_privilege_csr_mhpmevent_14(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_14), .io_now_privilege_csr_mhpmevent_15(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_15), .io_now_privilege_csr_mhpmevent_16(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_16), .io_now_privilege_csr_mhpmevent_17(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_17), .io_now_privilege_csr_mhpmevent_18(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_18), .io_now_privilege_csr_mhpmevent_19(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_19), .io_now_privilege_csr_mhpmevent_20(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_20), .io_now_privilege_csr_mhpmevent_21(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_21), .io_now_privilege_csr_mhpmevent_22(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_22), .io_now_privilege_csr_mhpmevent_23(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_23), .io_now_privilege_csr_mhpmevent_24(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_24), .io_now_privilege_csr_mhpmevent_25(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_25), .io_now_privilege_csr_mhpmevent_26(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_26), .io_now_privilege_csr_mhpmevent_27(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_27), .io_now_privilege_csr_mhpmevent_28(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_28), .io_now_privilege_csr_mhpmeventh_0(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_0), .io_now_privilege_csr_mhpmeventh_1(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_1), .io_now_privilege_csr_mhpmeventh_2(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_2), .io_now_privilege_csr_mhpmeventh_3(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_3), .io_now_privilege_csr_mhpmeventh_4(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_4), .io_now_privilege_csr_mhpmeventh_5(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_5), .io_now_privilege_csr_mhpmeventh_6(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_6), .io_now_privilege_csr_mhpmeventh_7(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_7), .io_now_privilege_csr_mhpmeventh_8(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_8), .io_now_privilege_csr_mhpmeventh_9(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_9), .io_now_privilege_csr_mhpmeventh_10(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_10), .io_now_privilege_csr_mhpmeventh_11(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_11), .io_now_privilege_csr_mhpmeventh_12(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_12), .io_now_privilege_csr_mhpmeventh_13(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_13), .io_now_privilege_csr_mhpmeventh_14(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_14), .io_now_privilege_csr_mhpmeventh_15(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_15), .io_now_privilege_csr_mhpmeventh_16(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_16), .io_now_privilege_csr_mhpmeventh_17(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_17), .io_now_privilege_csr_mhpmeventh_18(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_18), .io_now_privilege_csr_mhpmeventh_19(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_19), .io_now_privilege_csr_mhpmeventh_20(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_20), .io_now_privilege_csr_mhpmeventh_21(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_21), .io_now_privilege_csr_mhpmeventh_22(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_22), .io_now_privilege_csr_mhpmeventh_23(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_23), .io_now_privilege_csr_mhpmeventh_24(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_24), .io_now_privilege_csr_mhpmeventh_25(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_25), .io_now_privilege_csr_mhpmeventh_26(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_26), .io_now_privilege_csr_mhpmeventh_27(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_27), .io_now_privilege_csr_mhpmeventh_28(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_28), .io_now_privilege_csr_stvec(sv_ref w_specCore_io_now_privilege_csr_stvec), .io_now_privilege_csr_scounteren(sv_ref w_specCore_io_now_privilege_csr_scounteren), .io_now_privilege_csr_senvcfg(sv_ref w_specCore_io_now_privilege_csr_senvcfg), .io_now_privilege_csr_scountinhibit(sv_ref w_specCore_io_now_privilege_csr_scountinhibit), .io_now_privilege_csr_sscratch(sv_ref w_specCore_io_now_privilege_csr_sscratch), .io_now_privilege_csr_sepc(sv_ref w_specCore_io_now_privilege_csr_sepc), .io_now_privilege_csr_scause(sv_ref w_specCore_io_now_privilege_csr_scause), .io_now_privilege_csr_stval(sv_ref w_specCore_io_now_privilege_csr_stval), .io_now_privilege_csr_satp(sv_ref w_specCore_io_now_privilege_csr_satp), .io_now_privilege_csr_stimecmp(sv_ref w_specCore_io_now_privilege_csr_stimecmp), .io_now_privilege_csr_stimecmph(sv_ref w_specCore_io_now_privilege_csr_stimecmph), .io_next_pc(sv_ref w_specCore_io_next_pc), .io_next_reg_0(sv_ref w_specCore_io_next_reg_0), .io_next_reg_1(sv_ref w_specCore_io_next_reg_1), .io_next_reg_2(sv_ref w_specCore_io_next_reg_2), .io_next_reg_3(sv_ref w_specCore_io_next_reg_3), .io_next_reg_4(sv_ref w_specCore_io_next_reg_4), .io_next_reg_5(sv_ref w_specCore_io_next_reg_5), .io_next_reg_6(sv_ref w_specCore_io_next_reg_6), .io_next_reg_7(sv_ref w_specCore_io_next_reg_7), .io_next_reg_8(sv_ref w_specCore_io_next_reg_8), .io_next_reg_9(sv_ref w_specCore_io_next_reg_9), .io_next_reg_10(sv_ref w_specCore_io_next_reg_10), .io_next_reg_11(sv_ref w_specCore_io_next_reg_11), .io_next_reg_12(sv_ref w_specCore_io_next_reg_12), .io_next_reg_13(sv_ref w_specCore_io_next_reg_13), .io_next_reg_14(sv_ref w_specCore_io_next_reg_14), .io_next_reg_15(sv_ref w_specCore_io_next_reg_15), .io_next_reg_16(sv_ref w_specCore_io_next_reg_16), .io_next_reg_17(sv_ref w_specCore_io_next_reg_17), .io_next_reg_18(sv_ref w_specCore_io_next_reg_18), .io_next_reg_19(sv_ref w_specCore_io_next_reg_19), .io_next_reg_20(sv_ref w_specCore_io_next_reg_20), .io_next_reg_21(sv_ref w_specCore_io_next_reg_21), .io_next_reg_22(sv_ref w_specCore_io_next_reg_22), .io_next_reg_23(sv_ref w_specCore_io_next_reg_23), .io_next_reg_24(sv_ref w_specCore_io_next_reg_24), .io_next_reg_25(sv_ref w_specCore_io_next_reg_25), .io_next_reg_26(sv_ref w_specCore_io_next_reg_26), .io_next_reg_27(sv_ref w_specCore_io_next_reg_27), .io_next_reg_28(sv_ref w_specCore_io_next_reg_28), .io_next_reg_29(sv_ref w_specCore_io_next_reg_29), .io_next_reg_30(sv_ref w_specCore_io_next_reg_30), .io_next_reg_31(sv_ref w_specCore_io_next_reg_31), .io_next_privilege_mode(sv_ref w_specCore_io_next_privilege_mode), .io_next_privilege_csr_mvendorid(sv_ref w_specCore_io_next_privilege_csr_mvendorid), .io_next_privilege_csr_marchid(sv_ref w_specCore_io_next_privilege_csr_marchid), .io_next_privilege_csr_mimpid(sv_ref w_specCore_io_next_privilege_csr_mimpid), .io_next_privilege_csr_mhartid(sv_ref w_specCore_io_next_privilege_csr_mhartid), .io_next_privilege_csr_mstatus(sv_ref w_specCore_io_next_privilege_csr_mstatus), .io_next_privilege_csr_misa(sv_ref w_specCore_io_next_privilege_csr_misa), .io_next_privilege_csr_medeleg(sv_ref w_specCore_io_next_privilege_csr_medeleg), .io_next_privilege_csr_mideleg(sv_ref w_specCore_io_next_privilege_csr_mideleg), .io_next_privilege_csr_mie(sv_ref w_specCore_io_next_privilege_csr_mie), .io_next_privilege_csr_mtvec(sv_ref w_specCore_io_next_privilege_csr_mtvec), .io_next_privilege_csr_mcounteren(sv_ref w_specCore_io_next_privilege_csr_mcounteren), .io_next_privilege_csr_mscratch(sv_ref w_specCore_io_next_privilege_csr_mscratch), .io_next_privilege_csr_mepc(sv_ref w_specCore_io_next_privilege_csr_mepc), .io_next_privilege_csr_mcause(sv_ref w_specCore_io_next_privilege_csr_mcause), .io_next_privilege_csr_mip(sv_ref w_specCore_io_next_privilege_csr_mip), .io_next_privilege_csr_mtval(sv_ref w_specCore_io_next_privilege_csr_mtval), .io_next_privilege_csr_pmpcfg_0(sv_ref w_specCore_io_next_privilege_csr_pmpcfg_0), .io_next_privilege_csr_pmpcfg_1(sv_ref w_specCore_io_next_privilege_csr_pmpcfg_1), .io_next_privilege_csr_pmpcfg_2(sv_ref w_specCore_io_next_privilege_csr_pmpcfg_2), .io_next_privilege_csr_pmpcfg_3(sv_ref w_specCore_io_next_privilege_csr_pmpcfg_3), .io_next_privilege_csr_pmpaddr_0(sv_ref w_specCore_io_next_privilege_csr_pmpaddr_0), .io_next_privilege_csr_pmpaddr_1(sv_ref w_specCore_io_next_privilege_csr_pmpaddr_1), .io_next_privilege_csr_pmpaddr_2(sv_ref w_specCore_io_next_privilege_csr_pmpaddr_2), .io_next_privilege_csr_pmpaddr_3(sv_ref w_specCore_io_next_privilege_csr_pmpaddr_3), .io_next_privilege_csr_stvec(sv_ref w_specCore_io_next_privilege_csr_stvec), .io_next_privilege_csr_scounteren(sv_ref w_specCore_io_next_privilege_csr_scounteren), .io_next_privilege_csr_sscratch(sv_ref w_specCore_io_next_privilege_csr_sscratch), .io_next_privilege_csr_sepc(sv_ref w_specCore_io_next_privilege_csr_sepc), .io_next_privilege_csr_scause(sv_ref w_specCore_io_next_privilege_csr_scause), .io_next_privilege_csr_stval(sv_ref w_specCore_io_next_privilege_csr_stval), .io_next_privilege_csr_satp(sv_ref w_specCore_io_next_privilege_csr_satp), .io_commit_exception(sv_ref w_specCore_io_commit_exception), .io_commit_readRs1(sv_ref w_specCore_io_commit_readRs1), .io_commit_rs1Addr(sv_ref w_specCore_io_commit_rs1Addr), .io_commit_readRs2(sv_ref w_specCore_io_commit_readRs2), .io_commit_rs2Addr(sv_ref w_specCore_io_commit_rs2Addr), .io_commit_rdAddr(sv_ref w_specCore_io_commit_rdAddr), .io_commit_rdData(sv_ref w_specCore_io_commit_rdData), .div__T_661_zero_unknown(sv_ref w___fv_specCore_div__T_661_zero_unknown), .div__T_679_zero_unknown(sv_ref w___fv_specCore_div__T_679_zero_unknown), .rem__T_694_zero_unknown(sv_ref w___fv_specCore_rem__T_694_zero_unknown), .rem__T_710_zero_unknown(sv_ref w___fv_specCore_rem__T_710_zero_unknown) ].

Definition observer_module := #[ module CheckerWithAction ( output logic sv_ref w_property_0, output logic sv_ref w_property_1, output logic sv_ref w_property_2, output logic sv_ref w_property_3, output logic sv_ref w_property_4, output logic sv_ref w_property_5, output logic sv_ref w_property_6, output logic sv_ref w_property_7, output logic sv_ref w_property_8, output logic sv_ref w_property_9, output logic sv_ref w_property_10, output logic sv_ref w_property_11, output logic sv_ref w_property_12, output logic sv_ref w_property_13, output logic sv_ref w_property_14, output logic sv_ref w_property_15, output logic sv_ref w_property_16, output logic sv_ref w_property_17, output logic sv_ref w_property_18, output logic sv_ref w_property_19, output logic sv_ref w_property_20, output logic sv_ref w_property_21, output logic sv_ref w_property_22, output logic sv_ref w_property_23, output logic sv_ref w_property_24, output logic sv_ref w_property_25, output logic sv_ref w_property_26, output logic sv_ref w_property_27, output logic sv_ref w_property_28, output logic sv_ref w_property_29, output logic sv_ref w_property_30, output logic sv_ref w_property_31, output logic sv_ref w_property_32, output logic sv_ref w_property_33, output logic sv_ref w_property_34, output logic sv_ref w_property_35, output logic sv_ref w_property_36, output logic sv_ref w_property_37, output logic sv_ref w_property_38, output logic sv_ref w_property_39, output logic sv_ref w_property_40, output logic sv_ref w_property_41, output logic sv_ref w_property_42, output logic sv_ref w_property_43, output logic sv_ref w_property_44, output logic sv_ref w_property_45, output logic sv_ref w_property_46, output logic sv_ref w_property_47, output logic sv_ref w_property_48, output logic sv_ref w_property_49, output logic sv_ref w_property_50, output logic sv_ref w_property_51, output logic sv_ref w_property_52, output logic sv_ref w_property_53, output logic sv_ref w_property_54, output logic sv_ref w_property_55, output logic sv_ref w_property_56, output logic sv_ref w_property_57, output logic sv_ref w_property_58, output logic sv_ref w_property_59, output logic sv_ref w_property_60, output logic sv_ref w_property_61, output logic sv_ref w_property_62, output logic sv_ref w_property_63, output logic sv_ref w_property_64, output logic sv_ref w_property_65, output logic sv_ref w_property_66, output logic sv_ref w_property_67, output logic sv_ref w_property_68, output logic sv_ref w_property_69, output logic sv_ref w_property_70 ); always_comb begin end endmodule ].

Definition observer_decls := hupds generated_decls (declsVModuleDecl observer_module).

Definition monitor_446 : VStatementItem := #[ sv_statement
begin
  sv_ref w_property_0 = 1'd1;
  sv_ref w_property_1 = 1'd1;
  sv_ref w_property_2 = 1'd1;
  sv_ref w_property_3 = 1'd1;
  sv_ref w_property_4 = 1'd1;
  sv_ref w_property_5 = 1'd1;
  sv_ref w_property_6 = 1'd1;
  sv_ref w_property_7 = 1'd1;
  sv_ref w_property_8 = 1'd1;
  sv_ref w_property_9 = 1'd1;
  sv_ref w_property_10 = 1'd1;
  sv_ref w_property_11 = 1'd1;
  sv_ref w_property_12 = 1'd1;
  sv_ref w_property_13 = 1'd1;
  sv_ref w_property_14 = 1'd1;
  sv_ref w_property_15 = 1'd1;
  sv_ref w_property_16 = 1'd1;
  sv_ref w_property_17 = 1'd1;
  sv_ref w_property_18 = 1'd1;
  sv_ref w_property_19 = 1'd1;
  sv_ref w_property_20 = 1'd1;
  sv_ref w_property_21 = 1'd1;
  sv_ref w_property_22 = 1'd1;
  sv_ref w_property_23 = 1'd1;
  sv_ref w_property_24 = 1'd1;
  sv_ref w_property_25 = 1'd1;
  sv_ref w_property_26 = 1'd1;
  sv_ref w_property_27 = 1'd1;
  sv_ref w_property_28 = 1'd1;
  sv_ref w_property_29 = 1'd1;
  sv_ref w_property_30 = 1'd1;
  sv_ref w_property_31 = 1'd1;
  sv_ref w_property_32 = 1'd1;
  sv_ref w_property_33 = 1'd1;
  sv_ref w_property_34 = 1'd1;
  sv_ref w_property_35 = 1'd1;
  sv_ref w_property_36 = 1'd1;
  sv_ref w_property_37 = 1'd1;
  sv_ref w_property_38 = 1'd1;
  sv_ref w_property_39 = 1'd1;
  sv_ref w_property_40 = 1'd1;
  sv_ref w_property_41 = 1'd1;
  sv_ref w_property_42 = 1'd1;
  sv_ref w_property_43 = 1'd1;
  sv_ref w_property_44 = 1'd1;
  sv_ref w_property_45 = 1'd1;
  sv_ref w_property_46 = 1'd1;
  sv_ref w_property_47 = 1'd1;
  sv_ref w_property_48 = 1'd1;
  sv_ref w_property_49 = 1'd1;
  sv_ref w_property_50 = 1'd1;
  sv_ref w_property_51 = 1'd1;
  sv_ref w_property_52 = 1'd1;
  sv_ref w_property_53 = 1'd1;
  sv_ref w_property_54 = 1'd1;
  sv_ref w_property_55 = 1'd1;
  sv_ref w_property_56 = 1'd1;
  sv_ref w_property_57 = 1'd1;
  sv_ref w_property_58 = 1'd1;
  sv_ref w_property_59 = 1'd1;
  sv_ref w_property_60 = 1'd1;
  sv_ref w_property_61 = 1'd1;
  sv_ref w_property_62 = 1'd1;
  sv_ref w_property_63 = 1'd1;
  sv_ref w_property_64 = 1'd1;
  sv_ref w_property_65 = 1'd1;
  sv_ref w_property_66 = 1'd1;
  sv_ref w_property_67 = 1'd1;
  sv_ref w_property_68 = 1'd1;
  sv_ref w_property_69 = 1'd1;
  sv_ref w_property_70 = 1'd1;
  begin
    if ((sv_ref w__checkInst_T & (~sv_ref w_reset)))
      sv_ref w_property_0 = (sv_ref w_io_instCommit_inst[15:0] == sv_ref w_io_fetch_0_data);
    if ((sv_ref w__checkInst_T & sv_ref w__checkInst_T_4))
      sv_ref w_property_1 = (sv_ref w_io_instCommit_inst[31:16] == sv_ref w_io_fetch_1_data);
    if ((sv_ref w__checkInst_T_20 & sv_ref w__checkInst_T_4))
      sv_ref w_property_2 = sv_ref w_io_tlb_1_valid;
    if ((sv_ref w__checkInst_T_20 & sv_ref w__checkInst_T_4))
      sv_ref w_property_3 = (sv_ref w_io_tlb_1_addr == sv_ref w_specCore_io_tlb_Anotherread_1_addr);
    if ((sv_ref w__checkInst_T_28 & sv_ref w__checkInst_T_4))
      sv_ref w_property_4 = sv_ref w_io_tlb_2_valid;
    if ((sv_ref w__checkInst_T_28 & sv_ref w__checkInst_T_4))
      sv_ref w_property_5 = (sv_ref w_io_tlb_2_addr == sv_ref w_specCore_io_tlb_Anotherread_2_addr);
    if ((sv_ref w__checkInst_T_44 & sv_ref w__checkInst_T_4))
      sv_ref w_property_6 = sv_ref w_io_tlb_4_valid;
    if ((sv_ref w__checkInst_T_44 & sv_ref w__checkInst_T_4))
      sv_ref w_property_7 = (sv_ref w_io_tlb_4_addr == sv_ref w_specCore_io_tlb_Anotherread_4_addr);
    if ((sv_ref w__checkInst_T_52 & sv_ref w__checkInst_T_4))
      sv_ref w_property_8 = sv_ref w_io_tlb_5_valid;
    if ((sv_ref w__checkInst_T_52 & sv_ref w__checkInst_T_4))
      sv_ref w_property_9 = (sv_ref w_io_tlb_5_addr == sv_ref w_specCore_io_tlb_Anotherread_5_addr);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_10 = (sv_ref w_io_fetchPA_valid == sv_ref w_specCore_io_fetchValid);
    if (((sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_fetchValid) & sv_ref w__checkInst_T_4))
      sv_ref w_property_11 = (sv_ref w_io_fetchPA_bits == sv_ref w_specCore_io_iFetchpc);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_12 = (sv_ref w__checkInst_T_68 == sv_ref w_specCore_io_fence_order);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_13 = ((~sv_ref w_specCore_io_fence_instruction) | sv_ref w_io_fence_instruction);
    if (((sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_fence_translation) & sv_ref w__checkInst_T_4))
      sv_ref w_property_14 = sv_ref w_io_fence_translation;
    if ((sv_ref w__GEN_178 & sv_ref w__checkInst_T_4))
      sv_ref w_property_15 = (sv_ref w_io_fence_allVA | ((~sv_ref w_specCore_io_fence_allVA) & (sv_ref w_io_fence_vpn == sv_ref w_specCore_io_fence_vpn)));
    if ((sv_ref w__GEN_178 & sv_ref w__checkInst_T_4))
      sv_ref w_property_16 = (sv_ref w_io_fence_allASID | ((~sv_ref w_specCore_io_fence_allASID) & (sv_ref w_io_fence_asid == sv_ref w_specCore_io_fence_asid)));
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_17 = (sv_ref w_io_mem_read_valid == sv_ref w_specCore_io_mem_read_valid);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_18 = (sv_ref w_io_mem_write_valid == sv_ref w_specCore_io_mem_write_valid);
    if (((sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_mem_read_valid) & sv_ref w__checkInst_T_4))
      sv_ref w_property_19 = (sv_ref w_io_mem_read_addr == sv_ref w_specCore_io_mem_read_addr);
    if ((sv_ref w__GEN_189 & sv_ref w__checkInst_T_4))
      sv_ref w_property_20 = (sv_ref w_io_mem_read_memWidth == sv_ref w_specCore_io_mem_read_memWidth);
    if (((sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_mem_write_valid) & sv_ref w__checkInst_T_4))
      sv_ref w_property_21 = (sv_ref w_io_mem_write_addr == sv_ref w_specCore_io_mem_write_addr);
    if ((sv_ref w__GEN_195 & sv_ref w__checkInst_T_4))
      sv_ref w_property_22 = (sv_ref w_io_mem_write_memWidth == sv_ref w_specCore_io_mem_write_memWidth);
    if ((sv_ref w__GEN_195 & sv_ref w__checkInst_T_4))
      sv_ref w_property_23 = (sv_ref w__T_25 == 64'h0x0);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_24 = (sv_ref w_io_instCommit_npc == sv_ref w_specCore_io_next_pc);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_25 = (sv_ref w_io_instCommit_excp == sv_ref w_specCore_io_commit_exception);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_26 = (sv_ref w_io_interrupt == (|sv_ref w_specCore_io_event_intrNO));
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_27 = (sv_ref w_io_nextPrivilege_mode == sv_ref w_specCore_io_next_privilege_mode);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_28 = (sv_ref w_io_nextPrivilege_csr_misa == sv_ref w_specCore_io_next_privilege_csr_misa);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_29 = (sv_ref w_io_nextPrivilege_csr_mvendorid == sv_ref w_specCore_io_next_privilege_csr_mvendorid);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_30 = (sv_ref w_io_nextPrivilege_csr_marchid == sv_ref w_specCore_io_next_privilege_csr_marchid);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_31 = (sv_ref w_io_nextPrivilege_csr_mimpid == sv_ref w_specCore_io_next_privilege_csr_mimpid);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_32 = (sv_ref w_io_nextPrivilege_csr_mhartid == sv_ref w_specCore_io_next_privilege_csr_mhartid);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_33 = (sv_ref w_io_nextPrivilege_csr_mstatus == sv_ref w_specCore_io_next_privilege_csr_mstatus);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_34 = (sv_ref w_io_nextPrivilege_csr_mscratch == sv_ref w_specCore_io_next_privilege_csr_mscratch);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_35 = (sv_ref w_io_nextPrivilege_csr_mtvec == sv_ref w_specCore_io_next_privilege_csr_mtvec);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_36 = (sv_ref w_io_nextPrivilege_csr_mcounteren == sv_ref w_specCore_io_next_privilege_csr_mcounteren);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_37 = (sv_ref w_io_nextPrivilege_csr_mip == sv_ref w_specCore_io_next_privilege_csr_mip);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_38 = (sv_ref w_io_nextPrivilege_csr_mie == sv_ref w_specCore_io_next_privilege_csr_mie);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_39 = (sv_ref w_io_nextPrivilege_csr_mepc == sv_ref w_specCore_io_next_privilege_csr_mepc);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_40 = (sv_ref w_io_nextPrivilege_csr_mcause == sv_ref w_specCore_io_next_privilege_csr_mcause);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_41 = (sv_ref w_io_nextPrivilege_csr_mtval == sv_ref w_specCore_io_next_privilege_csr_mtval);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_42 = (sv_ref w_io_nextPrivilege_csr_medeleg == sv_ref w_specCore_io_next_privilege_csr_medeleg);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_43 = (sv_ref w_io_nextPrivilege_csr_mideleg == sv_ref w_specCore_io_next_privilege_csr_mideleg);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_44 = (sv_ref w_io_nextPrivilege_csr_scounteren == sv_ref w_specCore_io_next_privilege_csr_scounteren);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_45 = (sv_ref w_io_nextPrivilege_csr_scause == sv_ref w_specCore_io_next_privilege_csr_scause);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_46 = (sv_ref w_io_nextPrivilege_csr_stvec == sv_ref w_specCore_io_next_privilege_csr_stvec);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_47 = (sv_ref w_io_nextPrivilege_csr_sepc == sv_ref w_specCore_io_next_privilege_csr_sepc);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_48 = (sv_ref w_io_nextPrivilege_csr_stval == sv_ref w_specCore_io_next_privilege_csr_stval);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_49 = (sv_ref w_io_nextPrivilege_csr_mstatus == sv_ref w_specCore_io_next_privilege_csr_mstatus);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_50 = (sv_ref w_io_nextPrivilege_csr_mie == sv_ref w_specCore_io_next_privilege_csr_mie);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_51 = (sv_ref w_io_nextPrivilege_csr_mip == sv_ref w_specCore_io_next_privilege_csr_mip);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_52 = (sv_ref w_io_nextPrivilege_csr_sscratch == sv_ref w_specCore_io_next_privilege_csr_sscratch);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_53 = (sv_ref w_io_nextPrivilege_csr_satp == sv_ref w_specCore_io_next_privilege_csr_satp);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_54 = (sv_ref w_io_nextPrivilege_csr_pmpcfg_0 == sv_ref w_specCore_io_next_privilege_csr_pmpcfg_0);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_55 = (sv_ref w_io_nextPrivilege_csr_pmpcfg_1 == sv_ref w_specCore_io_next_privilege_csr_pmpcfg_1);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_56 = (sv_ref w_io_nextPrivilege_csr_pmpcfg_2 == sv_ref w_specCore_io_next_privilege_csr_pmpcfg_2);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_57 = (sv_ref w_io_nextPrivilege_csr_pmpcfg_3 == sv_ref w_specCore_io_next_privilege_csr_pmpcfg_3);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_58 = (sv_ref w_io_nextPrivilege_csr_pmpaddr_0 == sv_ref w_specCore_io_next_privilege_csr_pmpaddr_0);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_59 = (sv_ref w_io_nextPrivilege_csr_pmpaddr_1 == sv_ref w_specCore_io_next_privilege_csr_pmpaddr_1);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_60 = (sv_ref w_io_nextPrivilege_csr_pmpaddr_2 == sv_ref w_specCore_io_next_privilege_csr_pmpaddr_2);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_61 = (sv_ref w_io_nextPrivilege_csr_pmpaddr_3 == sv_ref w_specCore_io_next_privilege_csr_pmpaddr_3);
    if ((((sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_commit_readRs1) & sv_ref w__T_183) & sv_ref w__checkInst_T_4))
      sv_ref w_property_62 = (sv_ref w_io_writeback_rs1Data == 32'h0x0);
    if ((sv_ref w__GEN_242 & sv_ref w__checkInst_T_4))
      sv_ref w_property_63 = (sv_ref w_io_writeback_rs1Addr == sv_ref w_specCore_io_commit_rs1Addr);
    if ((((sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_commit_readRs2) & sv_ref w__T_192) & sv_ref w__checkInst_T_4))
      sv_ref w_property_64 = (sv_ref w_io_writeback_rs2Data == 32'h0x0);
    if ((sv_ref w__GEN_250 & sv_ref w__checkInst_T_4))
      sv_ref w_property_65 = (sv_ref w_io_writeback_rs2Addr == sv_ref w_specCore_io_commit_rs2Addr);
    if (((sv_ref w_io_instCommit_valid & sv_ref w__T_203) & sv_ref w__checkInst_T_4))
      sv_ref w_property_66 = (sv_ref w_io_writeback_rs1Data == sv_ref w_io_writeback_rs2Data);
    if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
      sv_ref w_property_67 = (sv_ref w_dutWrite == sv_ref w_specWrite);
    if (((sv_ref w_io_instCommit_valid & sv_ref w_specWrite) & sv_ref w__checkInst_T_4))
      sv_ref w_property_68 = (sv_ref w_io_writeback_rdAddr == sv_ref w_specCore_io_commit_rdAddr);
    if ((sv_ref w__GEN_262 & sv_ref w__checkInst_T_4))
      sv_ref w_property_69 = (sv_ref w_io_writeback_rdData == sv_ref w_specCore_io_commit_rdData);
    if ((sv_ref w__GEN_262 & sv_ref w__checkInst_T_4))
      sv_ref w_property_70 = (sv_ref w_io_writeback_rdData == sv_ref w__GEN_159);
  end
end
].

Definition observe_446 (state : State) := trsVStatementItem observer_decls fmapEmpty HMapEmpty nil state true monitor_446 HMapEmpty.

(* CheckerWithAction at CheckerWithAction.sv:11367:7 (src/main/scala/rvspeccore/checker/Checker.scala:151:13)
   sampled before the positive-edge update
   if (_checkInst_T & ~reset)
   assert(io_instCommit_inst[15:0] == io_fetch_0_data); *)

Definition property_0 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1078%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11371:7 (src/main/scala/rvspeccore/checker/Checker.scala:152:43)
   sampled before the positive-edge update
   if (_checkInst_T & _checkInst_T_4)
   assert(io_instCommit_inst[31:16] == io_fetch_1_data); *)

Definition property_1 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1079%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11375:7 (src/main/scala/rvspeccore/checker/Checker.scala:105:13)
   sampled before the positive-edge update
   if (_checkInst_T_20 & _checkInst_T_4)
   assert(io_tlb_1_valid); *)

Definition property_2 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1080%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11379:7 (src/main/scala/rvspeccore/checker/Checker.scala:106:13)
   sampled before the positive-edge update
   if (_checkInst_T_20 & _checkInst_T_4)
   assert(io_tlb_1_addr == specCore_io_tlb_Anotherread_1_addr); *)

Definition property_3 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1081%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11383:7 (src/main/scala/rvspeccore/checker/Checker.scala:105:13)
   sampled before the positive-edge update
   if (_checkInst_T_28 & _checkInst_T_4)
   assert(io_tlb_2_valid); *)

Definition property_4 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1082%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11387:7 (src/main/scala/rvspeccore/checker/Checker.scala:106:13)
   sampled before the positive-edge update
   if (_checkInst_T_28 & _checkInst_T_4)
   assert(io_tlb_2_addr == specCore_io_tlb_Anotherread_2_addr); *)

Definition property_5 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1083%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11391:7 (src/main/scala/rvspeccore/checker/Checker.scala:105:13)
   sampled before the positive-edge update
   if (_checkInst_T_44 & _checkInst_T_4)
   assert(io_tlb_4_valid); *)

Definition property_6 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1084%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11395:7 (src/main/scala/rvspeccore/checker/Checker.scala:106:13)
   sampled before the positive-edge update
   if (_checkInst_T_44 & _checkInst_T_4)
   assert(io_tlb_4_addr == specCore_io_tlb_Anotherread_4_addr); *)

Definition property_7 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1085%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11399:7 (src/main/scala/rvspeccore/checker/Checker.scala:105:13)
   sampled before the positive-edge update
   if (_checkInst_T_52 & _checkInst_T_4)
   assert(io_tlb_5_valid); *)

Definition property_8 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1086%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11403:7 (src/main/scala/rvspeccore/checker/Checker.scala:106:13)
   sampled before the positive-edge update
   if (_checkInst_T_52 & _checkInst_T_4)
   assert(io_tlb_5_addr == specCore_io_tlb_Anotherread_5_addr); *)

Definition property_9 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1087%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11407:7 (src/main/scala/rvspeccore/checker/Checker.scala:158:13)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_fetchPA_valid == specCore_io_fetchValid); *)

Definition property_10 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1088%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11411:7 (src/main/scala/rvspeccore/checker/Checker.scala:159:37)
   sampled before the positive-edge update
   if (io_instCommit_valid & specCore_io_fetchValid & _checkInst_T_4)
   assert(io_fetchPA_bits == specCore_io_iFetchpc); *)

Definition property_11 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1089%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11415:7 (src/main/scala/rvspeccore/checker/Checker.scala:168:13)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(_checkInst_T_68 == specCore_io_fence_order); *)

Definition property_12 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1090%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11419:7 (src/main/scala/rvspeccore/checker/Checker.scala:169:13)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(~specCore_io_fence_instruction | io_fence_instruction); *)

Definition property_13 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1091%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11423:7 (src/main/scala/rvspeccore/checker/Checker.scala:171:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & specCore_io_fence_translation & _checkInst_T_4)
   assert(io_fence_translation); *)

Definition property_14 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1092%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11427:7 (src/main/scala/rvspeccore/checker/Checker.scala:172:15)
   sampled before the positive-edge update
   if (_GEN_178 & _checkInst_T_4)
   assert(io_fence_allVA | ~specCore_io_fence_allVA & io_fence_vpn == specCore_io_fence_vpn); *)

Definition property_15 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1093%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11431:7 (src/main/scala/rvspeccore/checker/Checker.scala:173:15)
   sampled before the positive-edge update
   if (_GEN_178 & _checkInst_T_4)
   assert(io_fence_allASID | ~specCore_io_fence_allASID & io_fence_asid == specCore_io_fence_asid); *)

Definition property_16 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1094%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11435:7 (src/main/scala/rvspeccore/checker/Checker.scala:395:13)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_mem_read_valid == specCore_io_mem_read_valid); *)

Definition property_17 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1095%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11439:7 (src/main/scala/rvspeccore/checker/Checker.scala:396:13)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_mem_write_valid == specCore_io_mem_write_valid); *)

Definition property_18 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1096%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11443:7 (src/main/scala/rvspeccore/checker/Checker.scala:398:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & specCore_io_mem_read_valid & _checkInst_T_4)
   assert(io_mem_read_addr == specCore_io_mem_read_addr); *)

Definition property_19 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1097%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11447:7 (src/main/scala/rvspeccore/checker/Checker.scala:399:15)
   sampled before the positive-edge update
   if (_GEN_189 & _checkInst_T_4)
   assert(io_mem_read_memWidth == specCore_io_mem_read_memWidth); *)

Definition property_20 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1098%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11451:7 (src/main/scala/rvspeccore/checker/Checker.scala:402:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & specCore_io_mem_write_valid & _checkInst_T_4)
   assert(io_mem_write_addr == specCore_io_mem_write_addr); *)

Definition property_21 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1099%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11455:7 (src/main/scala/rvspeccore/checker/Checker.scala:403:15)
   sampled before the positive-edge update
   if (_GEN_195 & _checkInst_T_4)
   assert(io_mem_write_memWidth == specCore_io_mem_write_memWidth); *)

Definition property_22 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1100%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11459:7 (src/main/scala/rvspeccore/checker/Checker.scala:405:15)
   sampled before the positive-edge update
   if (_GEN_195 & _checkInst_T_4)
   assert(_T_25 == 64'h0); *)

Definition property_23 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1101%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11463:7 (src/main/scala/rvspeccore/checker/Checker.scala:411:39)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_instCommit_npc == specCore_io_next_pc); *)

Definition property_24 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1102%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11467:7 (src/main/scala/rvspeccore/checker/Checker.scala:413:11)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_instCommit_excp == specCore_io_commit_exception); *)

Definition property_25 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1103%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11471:7 (src/main/scala/rvspeccore/checker/Checker.scala:415:13)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_interrupt == |specCore_io_event_intrNO); *)

Definition property_26 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1104%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11475:7 (src/main/scala/rvspeccore/checker/Checker.scala:421:13)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_mode == specCore_io_next_privilege_mode); *)

Definition property_27 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1105%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11479:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_misa == specCore_io_next_privilege_csr_misa); *)

Definition property_28 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1106%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11483:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_mvendorid == specCore_io_next_privilege_csr_mvendorid); *)

Definition property_29 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1107%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11487:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_marchid == specCore_io_next_privilege_csr_marchid); *)

Definition property_30 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1108%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11491:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_mimpid == specCore_io_next_privilege_csr_mimpid); *)

Definition property_31 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1109%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11495:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_mhartid == specCore_io_next_privilege_csr_mhartid); *)

Definition property_32 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1110%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11499:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_mstatus == specCore_io_next_privilege_csr_mstatus); *)

Definition property_33 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1111%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11503:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_mscratch == specCore_io_next_privilege_csr_mscratch); *)

Definition property_34 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1112%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11507:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_mtvec == specCore_io_next_privilege_csr_mtvec); *)

Definition property_35 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1113%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11511:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_mcounteren == specCore_io_next_privilege_csr_mcounteren); *)

Definition property_36 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1114%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11515:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_mip == specCore_io_next_privilege_csr_mip); *)

Definition property_37 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1115%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11519:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_mie == specCore_io_next_privilege_csr_mie); *)

Definition property_38 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1116%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11523:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_mepc == specCore_io_next_privilege_csr_mepc); *)

Definition property_39 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1117%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11527:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_mcause == specCore_io_next_privilege_csr_mcause); *)

Definition property_40 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1118%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11531:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_mtval == specCore_io_next_privilege_csr_mtval); *)

Definition property_41 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1119%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11535:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_medeleg == specCore_io_next_privilege_csr_medeleg); *)

Definition property_42 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1120%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11539:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_mideleg == specCore_io_next_privilege_csr_mideleg); *)

Definition property_43 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1121%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11543:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_scounteren == specCore_io_next_privilege_csr_scounteren); *)

Definition property_44 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1122%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11547:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_scause == specCore_io_next_privilege_csr_scause); *)

Definition property_45 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1123%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11551:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_stvec == specCore_io_next_privilege_csr_stvec); *)

Definition property_46 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1124%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11555:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_sepc == specCore_io_next_privilege_csr_sepc); *)

Definition property_47 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1125%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11559:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_stval == specCore_io_next_privilege_csr_stval); *)

Definition property_48 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1126%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11563:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_mstatus == specCore_io_next_privilege_csr_mstatus); *)

Definition property_49 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1127%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11567:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_mie == specCore_io_next_privilege_csr_mie); *)

Definition property_50 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1128%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11571:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_mip == specCore_io_next_privilege_csr_mip); *)

Definition property_51 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1129%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11575:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_sscratch == specCore_io_next_privilege_csr_sscratch); *)

Definition property_52 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1130%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11579:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_satp == specCore_io_next_privilege_csr_satp); *)

Definition property_53 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1131%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11583:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_pmpcfg_0 == specCore_io_next_privilege_csr_pmpcfg_0); *)

Definition property_54 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1132%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11587:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_pmpcfg_1 == specCore_io_next_privilege_csr_pmpcfg_1); *)

Definition property_55 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1133%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11591:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_pmpcfg_2 == specCore_io_next_privilege_csr_pmpcfg_2); *)

Definition property_56 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1134%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11595:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_pmpcfg_3 == specCore_io_next_privilege_csr_pmpcfg_3); *)

Definition property_57 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1135%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11599:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_pmpaddr_0 == specCore_io_next_privilege_csr_pmpaddr_0); *)

Definition property_58 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1136%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11603:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_pmpaddr_1 == specCore_io_next_privilege_csr_pmpaddr_1); *)

Definition property_59 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1137%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11607:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_pmpaddr_2 == specCore_io_next_privilege_csr_pmpaddr_2); *)

Definition property_60 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1138%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11611:7 (src/main/scala/rvspeccore/checker/Checker.scala:423:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(io_nextPrivilege_csr_pmpaddr_3 == specCore_io_next_privilege_csr_pmpaddr_3); *)

Definition property_61 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1139%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11615:7 (src/main/scala/rvspeccore/checker/Checker.scala:430:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & specCore_io_commit_readRs1 & _T_183 & _checkInst_T_4)
   assert(io_writeback_rs1Data == 32'h0); *)

Definition property_62 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1140%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11619:7 (src/main/scala/rvspeccore/checker/Checker.scala:432:13)
   sampled before the positive-edge update
   if (_GEN_242 & _checkInst_T_4)
   assert(io_writeback_rs1Addr == specCore_io_commit_rs1Addr); *)

Definition property_63 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1141%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11623:7 (src/main/scala/rvspeccore/checker/Checker.scala:436:15)
   sampled before the positive-edge update
   if (io_instCommit_valid & specCore_io_commit_readRs2 & _T_192 & _checkInst_T_4)
   assert(io_writeback_rs2Data == 32'h0); *)

Definition property_64 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1142%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11627:7 (src/main/scala/rvspeccore/checker/Checker.scala:438:13)
   sampled before the positive-edge update
   if (_GEN_250 & _checkInst_T_4)
   assert(io_writeback_rs2Addr == specCore_io_commit_rs2Addr); *)

Definition property_65 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1143%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11631:7 (src/main/scala/rvspeccore/checker/Checker.scala:442:13)
   sampled before the positive-edge update
   if (io_instCommit_valid & _T_203 & _checkInst_T_4)
   assert(io_writeback_rs1Data == io_writeback_rs2Data); *)

Definition property_66 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1144%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11635:7 (src/main/scala/rvspeccore/checker/Checker.scala:447:11)
   sampled before the positive-edge update
   if (io_instCommit_valid & _checkInst_T_4)
   assert(dutWrite == specWrite); *)

Definition property_67 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1145%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11639:7 (src/main/scala/rvspeccore/checker/Checker.scala:449:13)
   sampled before the positive-edge update
   if (io_instCommit_valid & specWrite & _checkInst_T_4)
   assert(io_writeback_rdAddr == specCore_io_commit_rdAddr); *)

Definition property_68 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1146%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11643:7 (src/main/scala/rvspeccore/checker/Checker.scala:450:13)
   sampled before the positive-edge update
   if (_GEN_262 & _checkInst_T_4)
   assert(io_writeback_rdData == specCore_io_commit_rdData); *)

Definition property_69 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1147%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

(* CheckerWithAction at CheckerWithAction.sv:11647:7 (src/main/scala/rvspeccore/checker/Checker.scala:451:13)
   sampled before the positive-edge update
   if (_GEN_262 & _checkInst_T_4)
   assert(io_writeback_rdData == _GEN_159); *)

Definition property_70 (sample : Sample) := exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1148%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ zof bits = 1.

Definition generated_monitors_defined (sample : Sample) := (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1078%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1079%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1080%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1081%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1082%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1083%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1084%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1085%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1086%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1087%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1088%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1089%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1090%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1091%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1092%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1093%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1094%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1095%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1096%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1097%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1098%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1099%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1100%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1101%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1102%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1103%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1104%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1105%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1106%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1107%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1108%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1109%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1110%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1111%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1112%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1113%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1114%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1115%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1116%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1117%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1118%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1119%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1120%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1121%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1122%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1123%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1124%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1125%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1126%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1127%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1128%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1129%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1130%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1131%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1132%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1133%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1134%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1135%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1136%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1137%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1138%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1139%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1140%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1141%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1142%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1143%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1144%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1145%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1146%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1147%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2) /\ (exists updates pending value bits, observe_446 (fst (sample_state sample)) = Sret ((updates, pending), value) /\ sfind (N.to_nat 1148%N) updates = Sret (HMapBits bits) /\ szof bits = 1 /\ snof bits = false /\ 0 <= zof bits < 2).

Definition generated_sample (children : Children) (inputs registers : State) (sample : Sample) := generated_cycle children inputs registers (sample_state sample) /\ settled_defined (fst (sample_state sample)) = true /\ generated_monitors_defined sample /\ (exists inputs registers,
          trsVModuleInsMTrsInputs generated_decls fmapEmpty nil (fst (sample_state sample)) RiscvTrans_Verification.generated_inputs connections_1077 HMapEmpty = Sret inputs /\
          sfind (N.to_nat 1077%N) (fst (sample_state sample)) = Sret registers /\
          RiscvTrans_Verification.generated_sample (RiscvTrans_Verification.implementation_children (module_1 children)) inputs registers (sample_child_1077 sample) /\
          mtrs_func (RiscvTrans_Verification.implementation_transition (module_1 children)) inputs registers = (snd (RiscvTrans_Verification.sample_state (sample_child_1077 sample)), hfilter RiscvTrans_Verification.generated_outputs (fst (RiscvTrans_Verification.sample_state (sample_child_1077 sample))))).

Definition generated_assumes (sample : Sample) := RiscvTrans_Verification.generated_assumes (sample_child_1077 sample).

Definition generated_asserts (sample : Sample) := property_0 sample /\ property_1 sample /\ property_2 sample /\ property_3 sample /\ property_4 sample /\ property_5 sample /\ property_6 sample /\ property_7 sample /\ property_8 sample /\ property_9 sample /\ property_10 sample /\ property_11 sample /\ property_12 sample /\ property_13 sample /\ property_14 sample /\ property_15 sample /\ property_16 sample /\ property_17 sample /\ property_18 sample /\ property_19 sample /\ property_20 sample /\ property_21 sample /\ property_22 sample /\ property_23 sample /\ property_24 sample /\ property_25 sample /\ property_26 sample /\ property_27 sample /\ property_28 sample /\ property_29 sample /\ property_30 sample /\ property_31 sample /\ property_32 sample /\ property_33 sample /\ property_34 sample /\ property_35 sample /\ property_36 sample /\ property_37 sample /\ property_38 sample /\ property_39 sample /\ property_40 sample /\ property_41 sample /\ property_42 sample /\ property_43 sample /\ property_44 sample /\ property_45 sample /\ property_46 sample /\ property_47 sample /\ property_48 sample /\ property_49 sample /\ property_50 sample /\ property_51 sample /\ property_52 sample /\ property_53 sample /\ property_54 sample /\ property_55 sample /\ property_56 sample /\ property_57 sample /\ property_58 sample /\ property_59 sample /\ property_60 sample /\ property_61 sample /\ property_62 sample /\ property_63 sample /\ property_64 sample /\ property_65 sample /\ property_66 sample /\ property_67 sample /\ property_68 sample /\ property_69 sample /\ property_70 sample /\ RiscvTrans_Verification.generated_asserts (sample_child_1077 sample).

Definition generated_initial (state : State) := registers_defined state = true /\ (exists child, sfind (N.to_nat 1077%N) state = Sret child /\ RiscvTrans_Verification.generated_initial child).

Fixpoint registers_at (init_state : State) (trace : nat -> Sample) (k : nat) : State := match k with O => hfilter generated_registers init_state | S j => hfilter generated_registers (hupds (registers_at init_state trace j) (snd (sample_state (trace j)))) end.

Definition generated_legal_trace (children : Children) (init_state : State) (inputs : nat -> State) (trace : nat -> Sample) (k : nat) := generated_initial init_state /\ (exists b, sfind 1%nat (inputs 0%nat) = Sret (HMapBits b) /\ zof b = 1) /\ forall j, (j <= k)%nat -> inputs_defined (inputs j) = true /\ generated_sample children (inputs j) (registers_at init_state trace j) (trace j) /\ generated_assumes (trace j).
