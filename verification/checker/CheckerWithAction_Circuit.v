From Coq Require Import List ZArith Bool PeanoNat.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Instance native_vids : vid_t_c := {| vid_t := nat |}.
#[local] Instance native_vidops : vid_ops := {| vid_eq_dec := Nat.eq_dec |}.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Load "CheckerWithAction_Notation".
Local Notation "'native_items' body" := body (in custom ce_top at level 100, body custom ce_module at level 99).
Definition items_0 : @VModuleItems nat := #[ native_items
  logic sv_ref w_specCore_io_valid;
  logic [11:0] sv_ref w_specCore_io_irqLines;
  logic [31:0] sv_ref w_specCore_io_iFetchpc;
  logic sv_ref w_specCore_io_fetch_0_valid;
  logic [31:0] sv_ref w_specCore_io_fetch_0_addr;
  logic [15:0] sv_ref w_specCore_io_fetch_0_data;
  logic sv_ref w_specCore_io_fetch_0_fault;
  logic sv_ref w_specCore_io_fetch_1_valid;
  logic [31:0] sv_ref w_specCore_io_fetch_1_addr;
  logic [15:0] sv_ref w_specCore_io_fetch_1_data;
  logic sv_ref w_specCore_io_fetch_1_fault;
  logic sv_ref w_specCore_io_fetchValid;
  logic [31:0] sv_ref w_specCore_io_event_intrNO;
  logic sv_ref w_specCore_io_mem_read_valid;
  logic [31:0] sv_ref w_specCore_io_mem_read_addr;
  logic [5:0] sv_ref w_specCore_io_mem_read_memWidth;
  logic [31:0] sv_ref w_specCore_io_mem_read_data;
  logic sv_ref w_specCore_io_mem_write_valid;
  logic [31:0] sv_ref w_specCore_io_mem_write_addr;
  logic [5:0] sv_ref w_specCore_io_mem_write_memWidth;
  logic [31:0] sv_ref w_specCore_io_mem_write_data;
  logic [15:0] sv_ref w_specCore_io_fence_order;
  logic sv_ref w_specCore_io_fence_instruction;
  logic sv_ref w_specCore_io_fence_translation;
  logic sv_ref w_specCore_io_fence_allVA;
  logic sv_ref w_specCore_io_fence_allASID;
  logic [19:0] sv_ref w_specCore_io_fence_vpn;
  logic [8:0] sv_ref w_specCore_io_fence_asid;
  logic sv_ref w_specCore_io_tlb_Anotherread_1_valid;
  logic [31:0] sv_ref w_specCore_io_tlb_Anotherread_1_addr;
  logic [31:0] sv_ref w_specCore_io_tlb_Anotherread_1_data;
  logic sv_ref w_specCore_io_tlb_Anotherread_2_valid;
  logic [31:0] sv_ref w_specCore_io_tlb_Anotherread_2_addr;
  logic [31:0] sv_ref w_specCore_io_tlb_Anotherread_2_data;
  logic sv_ref w_specCore_io_tlb_Anotherread_4_valid;
  logic [31:0] sv_ref w_specCore_io_tlb_Anotherread_4_addr;
  logic [31:0] sv_ref w_specCore_io_tlb_Anotherread_4_data;
  logic sv_ref w_specCore_io_tlb_Anotherread_5_valid;
  logic [31:0] sv_ref w_specCore_io_tlb_Anotherread_5_addr;
  logic [31:0] sv_ref w_specCore_io_tlb_Anotherread_5_data;
  logic [31:0] sv_ref w_specCore_io_now_pc;
  logic [31:0] sv_ref w_specCore_io_now_reg_1;
  logic [31:0] sv_ref w_specCore_io_now_reg_2;
  logic [31:0] sv_ref w_specCore_io_now_reg_3;
  logic [31:0] sv_ref w_specCore_io_now_reg_4;
  logic [31:0] sv_ref w_specCore_io_now_reg_5;
  logic [31:0] sv_ref w_specCore_io_now_reg_6;
  logic [31:0] sv_ref w_specCore_io_now_reg_7;
  logic [31:0] sv_ref w_specCore_io_now_reg_8;
  logic [31:0] sv_ref w_specCore_io_now_reg_9;
  logic [31:0] sv_ref w_specCore_io_now_reg_10;
  logic [31:0] sv_ref w_specCore_io_now_reg_11;
  logic [31:0] sv_ref w_specCore_io_now_reg_12;
  logic [31:0] sv_ref w_specCore_io_now_reg_13;
  logic [31:0] sv_ref w_specCore_io_now_reg_14;
  logic [31:0] sv_ref w_specCore_io_now_reg_15;
  logic [31:0] sv_ref w_specCore_io_now_reg_16;
  logic [31:0] sv_ref w_specCore_io_now_reg_17;
  logic [31:0] sv_ref w_specCore_io_now_reg_18;
  logic [31:0] sv_ref w_specCore_io_now_reg_19;
  logic [31:0] sv_ref w_specCore_io_now_reg_20;
  logic [31:0] sv_ref w_specCore_io_now_reg_21;
  logic [31:0] sv_ref w_specCore_io_now_reg_22;
  logic [31:0] sv_ref w_specCore_io_now_reg_23;
].
Definition items_1 : @VModuleItems nat := #[ native_items
  logic [31:0] sv_ref w_specCore_io_now_reg_24;
  logic [31:0] sv_ref w_specCore_io_now_reg_25;
  logic [31:0] sv_ref w_specCore_io_now_reg_26;
  logic [31:0] sv_ref w_specCore_io_now_reg_27;
  logic [31:0] sv_ref w_specCore_io_now_reg_28;
  logic [31:0] sv_ref w_specCore_io_now_reg_29;
  logic [31:0] sv_ref w_specCore_io_now_reg_30;
  logic [31:0] sv_ref w_specCore_io_now_reg_31;
  logic [1:0] sv_ref w_specCore_io_now_privilege_mode;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mvendorid;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_marchid;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mimpid;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhartid;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mconfigptr;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mstatus;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_misa;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_medeleg;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mideleg;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mie;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mtvec;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mcounteren;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mstatush;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mscratch;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mepc;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mcause;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mip;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mtval;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_menvcfg;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_menvcfgh;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mseccfg;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mseccfgh;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpcfg_0;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpcfg_1;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpcfg_2;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpcfg_3;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpcfg_4;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpcfg_5;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpcfg_6;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpcfg_7;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpcfg_8;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpcfg_9;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpcfg_10;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpcfg_11;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpcfg_12;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpcfg_13;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpcfg_14;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpcfg_15;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_0;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_1;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_2;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_3;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_4;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_5;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_6;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_7;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_8;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_9;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_10;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_11;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_12;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_13;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_14;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_15;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_16;
].
Definition items_2 : @VModuleItems nat := #[ native_items
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_17;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_18;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_19;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_20;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_21;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_22;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_23;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_24;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_25;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_26;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_27;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_28;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_29;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_30;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_31;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_32;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_33;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_34;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_35;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_36;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_37;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_38;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_39;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_40;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_41;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_42;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_43;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_44;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_45;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_46;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_47;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_48;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_49;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_50;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_51;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_52;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_53;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_54;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_55;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_56;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_57;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_58;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_59;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_60;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_61;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_62;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_pmpaddr_63;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mcycle;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_minstret;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_0;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_1;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_2;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_3;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_4;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_5;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_6;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_7;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_8;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_9;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_10;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_11;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_12;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_13;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_14;
].
Definition items_3 : @VModuleItems nat := #[ native_items
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_15;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_16;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_17;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_18;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_19;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_20;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_21;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_22;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_23;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_24;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_25;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_26;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_27;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_28;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mcycleh;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_minstreth;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_0;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_1;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_2;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_3;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_4;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_5;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_6;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_7;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_8;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_9;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_10;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_11;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_12;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_13;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_14;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_15;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_16;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_17;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_18;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_19;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_20;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_21;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_22;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_23;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_24;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_25;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_26;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_27;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_28;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mcountinhibit;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_0;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_1;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_2;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_3;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_4;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_5;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_6;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_7;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_8;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_9;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_10;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_11;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_12;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_13;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_14;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_15;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_16;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_17;
].
Definition items_4 : @VModuleItems nat := #[ native_items
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_18;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_19;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_20;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_21;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_22;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_23;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_24;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_25;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_26;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_27;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmevent_28;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_0;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_1;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_2;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_3;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_4;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_5;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_6;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_7;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_8;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_9;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_10;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_11;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_12;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_13;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_14;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_15;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_16;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_17;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_18;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_19;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_20;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_21;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_22;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_23;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_24;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_25;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_26;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_27;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_28;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_stvec;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_scounteren;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_senvcfg;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_scountinhibit;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_sscratch;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_sepc;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_scause;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_stval;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_satp;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_stimecmp;
  logic [31:0] sv_ref w_specCore_io_now_privilege_csr_stimecmph;
  logic [31:0] sv_ref w_specCore_io_next_pc;
  logic [31:0] sv_ref w_specCore_io_next_reg_0;
  logic [31:0] sv_ref w_specCore_io_next_reg_1;
  logic [31:0] sv_ref w_specCore_io_next_reg_2;
  logic [31:0] sv_ref w_specCore_io_next_reg_3;
  logic [31:0] sv_ref w_specCore_io_next_reg_4;
  logic [31:0] sv_ref w_specCore_io_next_reg_5;
  logic [31:0] sv_ref w_specCore_io_next_reg_6;
  logic [31:0] sv_ref w_specCore_io_next_reg_7;
  logic [31:0] sv_ref w_specCore_io_next_reg_8;
  logic [31:0] sv_ref w_specCore_io_next_reg_9;
  logic [31:0] sv_ref w_specCore_io_next_reg_10;
  logic [31:0] sv_ref w_specCore_io_next_reg_11;
].
Definition items_5 : @VModuleItems nat := #[ native_items
  logic [31:0] sv_ref w_specCore_io_next_reg_12;
  logic [31:0] sv_ref w_specCore_io_next_reg_13;
  logic [31:0] sv_ref w_specCore_io_next_reg_14;
  logic [31:0] sv_ref w_specCore_io_next_reg_15;
  logic [31:0] sv_ref w_specCore_io_next_reg_16;
  logic [31:0] sv_ref w_specCore_io_next_reg_17;
  logic [31:0] sv_ref w_specCore_io_next_reg_18;
  logic [31:0] sv_ref w_specCore_io_next_reg_19;
  logic [31:0] sv_ref w_specCore_io_next_reg_20;
  logic [31:0] sv_ref w_specCore_io_next_reg_21;
  logic [31:0] sv_ref w_specCore_io_next_reg_22;
  logic [31:0] sv_ref w_specCore_io_next_reg_23;
  logic [31:0] sv_ref w_specCore_io_next_reg_24;
  logic [31:0] sv_ref w_specCore_io_next_reg_25;
  logic [31:0] sv_ref w_specCore_io_next_reg_26;
  logic [31:0] sv_ref w_specCore_io_next_reg_27;
  logic [31:0] sv_ref w_specCore_io_next_reg_28;
  logic [31:0] sv_ref w_specCore_io_next_reg_29;
  logic [31:0] sv_ref w_specCore_io_next_reg_30;
  logic [31:0] sv_ref w_specCore_io_next_reg_31;
  logic [1:0] sv_ref w_specCore_io_next_privilege_mode;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_mvendorid;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_marchid;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_mimpid;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_mhartid;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_mstatus;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_misa;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_medeleg;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_mideleg;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_mie;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_mtvec;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_mcounteren;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_mscratch;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_mepc;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_mcause;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_mip;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_mtval;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_pmpcfg_0;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_pmpcfg_1;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_pmpcfg_2;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_pmpcfg_3;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_pmpaddr_0;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_pmpaddr_1;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_pmpaddr_2;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_pmpaddr_3;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_stvec;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_scounteren;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_sscratch;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_sepc;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_scause;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_stval;
  logic [31:0] sv_ref w_specCore_io_next_privilege_csr_satp;
  logic sv_ref w_specCore_io_commit_exception;
  logic sv_ref w_specCore_io_commit_readRs1;
  logic [4:0] sv_ref w_specCore_io_commit_rs1Addr;
  logic sv_ref w_specCore_io_commit_readRs2;
  logic [4:0] sv_ref w_specCore_io_commit_rs2Addr;
  logic [4:0] sv_ref w_specCore_io_commit_rdAddr;
  logic [31:0] sv_ref w_specCore_io_commit_rdData;
  logic sv_ref w_checkInst_complete;
  logic sv_ref w__checkInst_T;
  logic sv_ref w__checkInst_T_4;
  logic sv_ref w__checkInst_T_20;
  logic sv_ref w__checkInst_T_28;
].
Definition items_6 : @VModuleItems nat := #[ native_items
  logic sv_ref w__checkInst_T_44;
  logic sv_ref w__checkInst_T_52;
  logic [15:0] sv_ref w__checkInst_T_68;
  logic [31:0] sv_ref w__GEN_1;
  logic [31:0] sv_ref w__GEN_2;
  logic [31:0] sv_ref w__GEN_3;
  logic [31:0] sv_ref w__GEN_4;
  logic [31:0] sv_ref w__GEN_5;
  logic [31:0] sv_ref w__GEN_6;
  logic [31:0] sv_ref w__GEN_7;
  logic [31:0] sv_ref w__GEN_8;
  logic [31:0] sv_ref w__GEN_9;
  logic [31:0] sv_ref w__GEN_10;
  logic [31:0] sv_ref w__GEN_11;
  logic [31:0] sv_ref w__GEN_12;
  logic [31:0] sv_ref w__GEN_13;
  logic [31:0] sv_ref w__GEN_14;
  logic [31:0] sv_ref w__GEN_15;
  logic [31:0] sv_ref w__GEN_16;
  logic [31:0] sv_ref w__GEN_17;
  logic [31:0] sv_ref w__GEN_18;
  logic [31:0] sv_ref w__GEN_19;
  logic [31:0] sv_ref w__GEN_20;
  logic [31:0] sv_ref w__GEN_21;
  logic [31:0] sv_ref w__GEN_22;
  logic [31:0] sv_ref w__GEN_23;
  logic [31:0] sv_ref w__GEN_24;
  logic [31:0] sv_ref w__GEN_25;
  logic [31:0] sv_ref w__GEN_26;
  logic [31:0] sv_ref w__GEN_27;
  logic [31:0] sv_ref w__GEN_28;
  logic [31:0] sv_ref w__GEN_29;
  logic [31:0] sv_ref w__GEN_30;
  logic [31:0] sv_ref w__GEN_31;
  logic [31:0] sv_ref w__GEN_33;
  logic [31:0] sv_ref w__GEN_34;
  logic [31:0] sv_ref w__GEN_35;
  logic [31:0] sv_ref w__GEN_36;
  logic [31:0] sv_ref w__GEN_37;
  logic [31:0] sv_ref w__GEN_38;
  logic [31:0] sv_ref w__GEN_39;
  logic [31:0] sv_ref w__GEN_40;
  logic [31:0] sv_ref w__GEN_41;
  logic [31:0] sv_ref w__GEN_42;
  logic [31:0] sv_ref w__GEN_43;
  logic [31:0] sv_ref w__GEN_44;
  logic [31:0] sv_ref w__GEN_45;
  logic [31:0] sv_ref w__GEN_46;
  logic [31:0] sv_ref w__GEN_47;
  logic [31:0] sv_ref w__GEN_48;
  logic [31:0] sv_ref w__GEN_49;
  logic [31:0] sv_ref w__GEN_50;
  logic [31:0] sv_ref w__GEN_51;
  logic [31:0] sv_ref w__GEN_52;
  logic [31:0] sv_ref w__GEN_53;
  logic [31:0] sv_ref w__GEN_54;
  logic [31:0] sv_ref w__GEN_55;
  logic [31:0] sv_ref w__GEN_56;
  logic [31:0] sv_ref w__GEN_57;
  logic [31:0] sv_ref w__GEN_58;
  logic [31:0] sv_ref w__GEN_59;
  logic [31:0] sv_ref w__GEN_60;
  logic [31:0] sv_ref w__GEN_61;
  logic [31:0] sv_ref w__GEN_62;
].
Definition items_7 : @VModuleItems nat := #[ native_items
  logic [31:0] sv_ref w__GEN_63;
  logic [31:0] sv_ref w__GEN_65;
  logic [31:0] sv_ref w__GEN_66;
  logic [31:0] sv_ref w__GEN_67;
  logic [31:0] sv_ref w__GEN_68;
  logic [31:0] sv_ref w__GEN_69;
  logic [31:0] sv_ref w__GEN_70;
  logic [31:0] sv_ref w__GEN_71;
  logic [31:0] sv_ref w__GEN_72;
  logic [31:0] sv_ref w__GEN_73;
  logic [31:0] sv_ref w__GEN_74;
  logic [31:0] sv_ref w__GEN_75;
  logic [31:0] sv_ref w__GEN_76;
  logic [31:0] sv_ref w__GEN_77;
  logic [31:0] sv_ref w__GEN_78;
  logic [31:0] sv_ref w__GEN_79;
  logic [31:0] sv_ref w__GEN_80;
  logic [31:0] sv_ref w__GEN_81;
  logic [31:0] sv_ref w__GEN_82;
  logic [31:0] sv_ref w__GEN_83;
  logic [31:0] sv_ref w__GEN_84;
  logic [31:0] sv_ref w__GEN_85;
  logic [31:0] sv_ref w__GEN_86;
  logic [31:0] sv_ref w__GEN_87;
  logic [31:0] sv_ref w__GEN_88;
  logic [31:0] sv_ref w__GEN_89;
  logic [31:0] sv_ref w__GEN_90;
  logic [31:0] sv_ref w__GEN_91;
  logic [31:0] sv_ref w__GEN_92;
  logic [31:0] sv_ref w__GEN_93;
  logic [31:0] sv_ref w__GEN_94;
  logic [31:0] sv_ref w__GEN_95;
  logic [63:0] sv_ref w__storeDataMask_T_1;
  logic [63:0] sv_ref w__storeDataMask_T_3;
  logic [63:0] sv_ref w__storeDataMask_T_5;
  logic [6:0] sv_ref w__GEN_160;
  logic [63:0] sv_ref w_storeDataMask;
  logic [31:0] sv_ref w__T_24;
  logic [63:0] sv_ref w__GEN_161;
  logic [63:0] sv_ref w__T_25;
  logic sv_ref w__T_183;
  logic sv_ref w__T_192;
  logic sv_ref w__T_202;
  logic sv_ref w__T_203;
  logic sv_ref w_dutWrite;
  logic sv_ref w_specWrite;
  logic [31:0] sv_ref w__GEN_128;
  logic [31:0] sv_ref w__GEN_129;
  logic [31:0] sv_ref w__GEN_130;
  logic [31:0] sv_ref w__GEN_131;
  logic [31:0] sv_ref w__GEN_132;
  logic [31:0] sv_ref w__GEN_133;
  logic [31:0] sv_ref w__GEN_134;
  logic [31:0] sv_ref w__GEN_135;
  logic [31:0] sv_ref w__GEN_136;
  logic [31:0] sv_ref w__GEN_137;
  logic [31:0] sv_ref w__GEN_138;
  logic [31:0] sv_ref w__GEN_139;
  logic [31:0] sv_ref w__GEN_140;
  logic [31:0] sv_ref w__GEN_141;
  logic [31:0] sv_ref w__GEN_142;
  logic [31:0] sv_ref w__GEN_143;
  logic [31:0] sv_ref w__GEN_144;
  logic [31:0] sv_ref w__GEN_145;
].
Definition items_8 : @VModuleItems nat := #[ native_items
  logic [31:0] sv_ref w__GEN_146;
  logic [31:0] sv_ref w__GEN_147;
  logic [31:0] sv_ref w__GEN_148;
  logic [31:0] sv_ref w__GEN_149;
  logic [31:0] sv_ref w__GEN_150;
  logic [31:0] sv_ref w__GEN_151;
  logic [31:0] sv_ref w__GEN_152;
  logic [31:0] sv_ref w__GEN_153;
  logic [31:0] sv_ref w__GEN_154;
  logic [31:0] sv_ref w__GEN_155;
  logic [31:0] sv_ref w__GEN_156;
  logic [31:0] sv_ref w__GEN_157;
  logic [31:0] sv_ref w__GEN_158;
  logic [31:0] sv_ref w__GEN_159;
  logic sv_ref w__GEN_162;
  logic sv_ref w__GEN_164;
  logic sv_ref w__GEN_166;
  logic sv_ref w__GEN_168;
  logic sv_ref w__GEN_170;
  logic sv_ref w__GEN_172;
  logic sv_ref w__GEN_178;
  logic sv_ref w__GEN_179;
  logic sv_ref w__GEN_189;
  logic sv_ref w__GEN_190;
  logic sv_ref w__GEN_195;
  logic sv_ref w__GEN_196;
  logic sv_ref w__GEN_242;
  logic sv_ref w__GEN_250;
  logic sv_ref w__GEN_262;
  logic sv_ref w__GEN_263;
  assign sv_ref w_checkInst_complete = ((sv_ref w_io_fetch_0_valid & (~sv_ref w_io_fetch_0_fault)) & (sv_ref w_io_fetch_1_valid & (~sv_ref w_io_fetch_1_fault)));
  assign sv_ref w__checkInst_T = (sv_ref w_io_instCommit_valid & sv_ref w_checkInst_complete);
  assign sv_ref w__checkInst_T_4 = (~sv_ref w_reset);
  assign sv_ref w__checkInst_T_20 = (sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_tlb_Anotherread_1_valid);
  assign sv_ref w__checkInst_T_28 = (sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_tlb_Anotherread_2_valid);
  assign sv_ref w__checkInst_T_44 = (sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_tlb_Anotherread_4_valid);
  assign sv_ref w__checkInst_T_52 = (sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_tlb_Anotherread_5_valid);
  assign sv_ref w__checkInst_T_68 = (sv_ref w_io_fence_order & sv_ref w_specCore_io_fence_order);
  assign sv_ref w__GEN_1 = (((5'h0x1) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_2 = (((5'h0x2) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_3 = (((5'h0x3) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_4 = (((5'h0x4) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_5 = (((5'h0x5) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_6 = (((5'h0x6) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_7 = (((5'h0x7) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_8 = (((5'h0x8) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_9 = (((5'h0x9) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_10 = (((5'h0xa) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_11 = (((5'h0xb) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_12 = (((5'h0xc) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_13 = (((5'h0xd) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_14 = (((5'h0xe) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_15 = (((5'h0xf) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_16 = (((5'h0x10) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_17 = (((5'h0x11) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_18 = (((5'h0x12) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_19 = (((5'h0x13) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_20 = (((5'h0x14) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_21 = (((5'h0x15) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_22 = (((5'h0x16) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_23 = (((5'h0x17) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_24 = (((5'h0x18) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_25 = (((5'h0x19) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_26 = (((5'h0x1a) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
].
Definition items_9 : @VModuleItems nat := #[ native_items
  assign sv_ref w__GEN_27 = (((5'h0x1b) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_28 = (((5'h0x1c) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_29 = (((5'h0x1d) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_30 = (((5'h0x1e) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_31 = (((5'h0x1f) == sv_ref w_io_writeback_rs1Addr) ? sv_ref w_io_writeback_rs1Data : (32'h0x0));
  assign sv_ref w__GEN_33 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_1 : (32'h0x0));
  assign sv_ref w__GEN_34 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_2 : (32'h0x0));
  assign sv_ref w__GEN_35 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_3 : (32'h0x0));
  assign sv_ref w__GEN_36 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_4 : (32'h0x0));
  assign sv_ref w__GEN_37 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_5 : (32'h0x0));
  assign sv_ref w__GEN_38 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_6 : (32'h0x0));
  assign sv_ref w__GEN_39 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_7 : (32'h0x0));
  assign sv_ref w__GEN_40 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_8 : (32'h0x0));
  assign sv_ref w__GEN_41 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_9 : (32'h0x0));
  assign sv_ref w__GEN_42 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_10 : (32'h0x0));
  assign sv_ref w__GEN_43 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_11 : (32'h0x0));
  assign sv_ref w__GEN_44 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_12 : (32'h0x0));
  assign sv_ref w__GEN_45 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_13 : (32'h0x0));
  assign sv_ref w__GEN_46 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_14 : (32'h0x0));
  assign sv_ref w__GEN_47 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_15 : (32'h0x0));
  assign sv_ref w__GEN_48 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_16 : (32'h0x0));
  assign sv_ref w__GEN_49 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_17 : (32'h0x0));
  assign sv_ref w__GEN_50 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_18 : (32'h0x0));
  assign sv_ref w__GEN_51 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_19 : (32'h0x0));
  assign sv_ref w__GEN_52 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_20 : (32'h0x0));
  assign sv_ref w__GEN_53 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_21 : (32'h0x0));
  assign sv_ref w__GEN_54 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_22 : (32'h0x0));
  assign sv_ref w__GEN_55 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_23 : (32'h0x0));
  assign sv_ref w__GEN_56 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_24 : (32'h0x0));
  assign sv_ref w__GEN_57 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_25 : (32'h0x0));
  assign sv_ref w__GEN_58 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_26 : (32'h0x0));
  assign sv_ref w__GEN_59 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_27 : (32'h0x0));
  assign sv_ref w__GEN_60 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_28 : (32'h0x0));
  assign sv_ref w__GEN_61 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_29 : (32'h0x0));
  assign sv_ref w__GEN_62 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_30 : (32'h0x0));
  assign sv_ref w__GEN_63 = (sv_ref w_specCore_io_commit_readRs1 ? sv_ref w__GEN_31 : (32'h0x0));
  assign sv_ref w__GEN_65 = (((5'h0x1) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_33);
  assign sv_ref w__GEN_66 = (((5'h0x2) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_34);
  assign sv_ref w__GEN_67 = (((5'h0x3) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_35);
  assign sv_ref w__GEN_68 = (((5'h0x4) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_36);
  assign sv_ref w__GEN_69 = (((5'h0x5) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_37);
  assign sv_ref w__GEN_70 = (((5'h0x6) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_38);
  assign sv_ref w__GEN_71 = (((5'h0x7) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_39);
  assign sv_ref w__GEN_72 = (((5'h0x8) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_40);
  assign sv_ref w__GEN_73 = (((5'h0x9) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_41);
  assign sv_ref w__GEN_74 = (((5'h0xa) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_42);
  assign sv_ref w__GEN_75 = (((5'h0xb) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_43);
  assign sv_ref w__GEN_76 = (((5'h0xc) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_44);
  assign sv_ref w__GEN_77 = (((5'h0xd) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_45);
  assign sv_ref w__GEN_78 = (((5'h0xe) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_46);
  assign sv_ref w__GEN_79 = (((5'h0xf) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_47);
  assign sv_ref w__GEN_80 = (((5'h0x10) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_48);
  assign sv_ref w__GEN_81 = (((5'h0x11) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_49);
  assign sv_ref w__GEN_82 = (((5'h0x12) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_50);
  assign sv_ref w__GEN_83 = (((5'h0x13) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_51);
  assign sv_ref w__GEN_84 = (((5'h0x14) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_52);
  assign sv_ref w__GEN_85 = (((5'h0x15) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_53);
  assign sv_ref w__GEN_86 = (((5'h0x16) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_54);
  assign sv_ref w__GEN_87 = (((5'h0x17) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_55);
  assign sv_ref w__GEN_88 = (((5'h0x18) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_56);
  assign sv_ref w__GEN_89 = (((5'h0x19) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_57);
  assign sv_ref w__GEN_90 = (((5'h0x1a) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_58);
  assign sv_ref w__GEN_91 = (((5'h0x1b) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_59);
  assign sv_ref w__GEN_92 = (((5'h0x1c) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_60);
].
Definition items_10 : @VModuleItems nat := #[ native_items
  assign sv_ref w__GEN_93 = (((5'h0x1d) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_61);
  assign sv_ref w__GEN_94 = (((5'h0x1e) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_62);
  assign sv_ref w__GEN_95 = (((5'h0x1f) == sv_ref w_io_writeback_rs2Addr) ? sv_ref w_io_writeback_rs2Data : sv_ref w__GEN_63);
  assign sv_ref w__storeDataMask_T_1 = (((6'h0x8) == sv_ref w_specCore_io_mem_write_memWidth) ? (64'h0xff) : (64'h0x0));
  assign sv_ref w__storeDataMask_T_3 = (((6'h0x10) == sv_ref w_specCore_io_mem_write_memWidth) ? (64'h0xffff) : sv_ref w__storeDataMask_T_1);
  assign sv_ref w__storeDataMask_T_5 = (((6'h0x20) == sv_ref w_specCore_io_mem_write_memWidth) ? (64'h0xffffffff) : sv_ref w__storeDataMask_T_3);
  assign sv_ref w__GEN_160 = $unsigned((7'((((7'd0) | ($unsigned((7'($unsigned((1'(((1'd0) | ((1'd0) << 32'd0))) & 1'h0x1))) & 7'h0x7f)) << 32'd6)) | ($unsigned((7'(sv_ref w_specCore_io_mem_write_memWidth) & 7'h0x7f)) << 32'd0))) & 7'h0x7f));
  assign sv_ref w_storeDataMask = (((7'h0x40) == sv_ref w__GEN_160) ? (64'h0xffffffffffffffff) : sv_ref w__storeDataMask_T_5);
  assign sv_ref w__T_24 = (sv_ref w_io_mem_write_data ^ sv_ref w_specCore_io_mem_write_data);
  assign sv_ref w__GEN_161 = $unsigned((64'((((64'd0) | ($unsigned((64'($unsigned((32'(((32'd0) | ((32'd0) << 32'd0))) & 32'h0xffffffff))) & 64'h0xffffffffffffffff)) << 32'd32)) | ($unsigned((64'(sv_ref w__T_24) & 64'h0xffffffffffffffff)) << 32'd0))) & 64'h0xffffffffffffffff));
  assign sv_ref w__T_25 = (sv_ref w__GEN_161 & sv_ref w_storeDataMask);
  assign sv_ref w__T_183 = (sv_ref w_io_writeback_rs1Addr == 5'h0x0);
  assign sv_ref w__T_192 = (sv_ref w_io_writeback_rs2Addr == 5'h0x0);
  assign sv_ref w__T_202 = (sv_ref w_specCore_io_commit_rs1Addr == sv_ref w_specCore_io_commit_rs2Addr);
  assign sv_ref w__T_203 = ((sv_ref w_specCore_io_commit_readRs1 & sv_ref w_specCore_io_commit_readRs2) & sv_ref w__T_202);
  assign sv_ref w_dutWrite = (sv_ref w_io_writeback_rdWen & (sv_ref w_io_writeback_rdAddr != 5'h0x0));
  assign sv_ref w_specWrite = ((~sv_ref w_specCore_io_commit_exception) & (sv_ref w_specCore_io_commit_rdAddr != 5'h0x0));
  assign sv_ref w__GEN_128 = sv_ref w_specCore_io_next_reg_0;
  assign sv_ref w__GEN_129 = (((5'h0x1) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_1 : sv_ref w__GEN_128);
  assign sv_ref w__GEN_130 = (((5'h0x2) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_2 : sv_ref w__GEN_129);
  assign sv_ref w__GEN_131 = (((5'h0x3) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_3 : sv_ref w__GEN_130);
  assign sv_ref w__GEN_132 = (((5'h0x4) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_4 : sv_ref w__GEN_131);
  assign sv_ref w__GEN_133 = (((5'h0x5) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_5 : sv_ref w__GEN_132);
  assign sv_ref w__GEN_134 = (((5'h0x6) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_6 : sv_ref w__GEN_133);
  assign sv_ref w__GEN_135 = (((5'h0x7) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_7 : sv_ref w__GEN_134);
  assign sv_ref w__GEN_136 = (((5'h0x8) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_8 : sv_ref w__GEN_135);
  assign sv_ref w__GEN_137 = (((5'h0x9) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_9 : sv_ref w__GEN_136);
  assign sv_ref w__GEN_138 = (((5'h0xa) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_10 : sv_ref w__GEN_137);
  assign sv_ref w__GEN_139 = (((5'h0xb) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_11 : sv_ref w__GEN_138);
  assign sv_ref w__GEN_140 = (((5'h0xc) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_12 : sv_ref w__GEN_139);
  assign sv_ref w__GEN_141 = (((5'h0xd) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_13 : sv_ref w__GEN_140);
  assign sv_ref w__GEN_142 = (((5'h0xe) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_14 : sv_ref w__GEN_141);
  assign sv_ref w__GEN_143 = (((5'h0xf) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_15 : sv_ref w__GEN_142);
  assign sv_ref w__GEN_144 = (((5'h0x10) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_16 : sv_ref w__GEN_143);
  assign sv_ref w__GEN_145 = (((5'h0x11) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_17 : sv_ref w__GEN_144);
  assign sv_ref w__GEN_146 = (((5'h0x12) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_18 : sv_ref w__GEN_145);
  assign sv_ref w__GEN_147 = (((5'h0x13) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_19 : sv_ref w__GEN_146);
  assign sv_ref w__GEN_148 = (((5'h0x14) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_20 : sv_ref w__GEN_147);
  assign sv_ref w__GEN_149 = (((5'h0x15) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_21 : sv_ref w__GEN_148);
  assign sv_ref w__GEN_150 = (((5'h0x16) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_22 : sv_ref w__GEN_149);
  assign sv_ref w__GEN_151 = (((5'h0x17) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_23 : sv_ref w__GEN_150);
  assign sv_ref w__GEN_152 = (((5'h0x18) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_24 : sv_ref w__GEN_151);
  assign sv_ref w__GEN_153 = (((5'h0x19) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_25 : sv_ref w__GEN_152);
  assign sv_ref w__GEN_154 = (((5'h0x1a) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_26 : sv_ref w__GEN_153);
  assign sv_ref w__GEN_155 = (((5'h0x1b) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_27 : sv_ref w__GEN_154);
  assign sv_ref w__GEN_156 = (((5'h0x1c) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_28 : sv_ref w__GEN_155);
  assign sv_ref w__GEN_157 = (((5'h0x1d) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_29 : sv_ref w__GEN_156);
  assign sv_ref w__GEN_158 = (((5'h0x1e) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_30 : sv_ref w__GEN_157);
  assign sv_ref w__GEN_159 = (((5'h0x1f) == sv_ref w_specCore_io_commit_rdAddr) ? sv_ref w_specCore_io_next_reg_31 : sv_ref w__GEN_158);
  assign sv_ref w__GEN_162 = (sv_ref w__checkInst_T & (~sv_ref w_reset));
  assign sv_ref w__GEN_164 = (sv_ref w__checkInst_T_20 & sv_ref w__checkInst_T_4);
  assign sv_ref w__GEN_166 = (sv_ref w__checkInst_T_28 & sv_ref w__checkInst_T_4);
  assign sv_ref w__GEN_168 = (sv_ref w__checkInst_T_44 & sv_ref w__checkInst_T_4);
  assign sv_ref w__GEN_170 = (sv_ref w__checkInst_T_52 & sv_ref w__checkInst_T_4);
  assign sv_ref w__GEN_172 = (sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4);
  assign sv_ref w__GEN_178 = (sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_fence_translation);
  assign sv_ref w__GEN_179 = ((sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_fence_translation) & sv_ref w__checkInst_T_4);
  assign sv_ref w__GEN_189 = (sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_mem_read_valid);
  assign sv_ref w__GEN_190 = ((sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_mem_read_valid) & sv_ref w__checkInst_T_4);
  assign sv_ref w__GEN_195 = (sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_mem_write_valid);
  assign sv_ref w__GEN_196 = ((sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_mem_write_valid) & sv_ref w__checkInst_T_4);
  assign sv_ref w__GEN_242 = (sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_commit_readRs1);
  assign sv_ref w__GEN_250 = (sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_commit_readRs2);
  assign sv_ref w__GEN_262 = (sv_ref w_io_instCommit_valid & sv_ref w_specWrite);
].
Definition items_11 : @VModuleItems nat := #[ native_items
  assign sv_ref w__GEN_263 = ((sv_ref w_io_instCommit_valid & sv_ref w_specWrite) & sv_ref w__checkInst_T_4);
  assign sv_ref w_io_fetch_0_valid = sv_ref w_specCore_io_fetch_0_valid;
  assign sv_ref w_io_fetch_0_addr = sv_ref w_specCore_io_fetch_0_addr;
  assign sv_ref w_io_fetch_1_valid = sv_ref w_specCore_io_fetch_1_valid;
  assign sv_ref w_io_fetch_1_addr = sv_ref w_specCore_io_fetch_1_addr;
  assign sv_ref w_specCore_io_valid = sv_ref w_io_instCommit_valid;
  assign sv_ref w_specCore_io_irqLines = sv_ref w_io_irqLines;
  assign sv_ref w_specCore_io_fetch_0_data = sv_ref w_io_fetch_0_data;
  assign sv_ref w_specCore_io_fetch_0_fault = sv_ref w_io_fetch_0_fault;
  assign sv_ref w_specCore_io_fetch_1_data = sv_ref w_io_fetch_1_data;
  assign sv_ref w_specCore_io_fetch_1_fault = sv_ref w_io_fetch_1_fault;
  assign sv_ref w_specCore_io_mem_read_data = sv_ref w_io_mem_read_data;
  assign sv_ref w_specCore_io_tlb_Anotherread_1_data = sv_ref w_io_tlb_1_data;
  assign sv_ref w_specCore_io_tlb_Anotherread_2_data = sv_ref w_io_tlb_2_data;
  assign sv_ref w_specCore_io_tlb_Anotherread_4_data = sv_ref w_io_tlb_4_data;
  assign sv_ref w_specCore_io_tlb_Anotherread_5_data = sv_ref w_io_tlb_5_data;
  assign sv_ref w_specCore_io_now_pc = sv_ref w_io_instCommit_pc;
  assign sv_ref w_specCore_io_now_reg_1 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_65 : sv_ref w__GEN_33);
  assign sv_ref w_specCore_io_now_reg_2 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_66 : sv_ref w__GEN_34);
  assign sv_ref w_specCore_io_now_reg_3 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_67 : sv_ref w__GEN_35);
  assign sv_ref w_specCore_io_now_reg_4 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_68 : sv_ref w__GEN_36);
  assign sv_ref w_specCore_io_now_reg_5 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_69 : sv_ref w__GEN_37);
  assign sv_ref w_specCore_io_now_reg_6 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_70 : sv_ref w__GEN_38);
  assign sv_ref w_specCore_io_now_reg_7 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_71 : sv_ref w__GEN_39);
  assign sv_ref w_specCore_io_now_reg_8 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_72 : sv_ref w__GEN_40);
  assign sv_ref w_specCore_io_now_reg_9 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_73 : sv_ref w__GEN_41);
  assign sv_ref w_specCore_io_now_reg_10 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_74 : sv_ref w__GEN_42);
  assign sv_ref w_specCore_io_now_reg_11 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_75 : sv_ref w__GEN_43);
  assign sv_ref w_specCore_io_now_reg_12 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_76 : sv_ref w__GEN_44);
  assign sv_ref w_specCore_io_now_reg_13 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_77 : sv_ref w__GEN_45);
  assign sv_ref w_specCore_io_now_reg_14 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_78 : sv_ref w__GEN_46);
  assign sv_ref w_specCore_io_now_reg_15 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_79 : sv_ref w__GEN_47);
  assign sv_ref w_specCore_io_now_reg_16 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_80 : sv_ref w__GEN_48);
  assign sv_ref w_specCore_io_now_reg_17 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_81 : sv_ref w__GEN_49);
  assign sv_ref w_specCore_io_now_reg_18 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_82 : sv_ref w__GEN_50);
  assign sv_ref w_specCore_io_now_reg_19 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_83 : sv_ref w__GEN_51);
  assign sv_ref w_specCore_io_now_reg_20 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_84 : sv_ref w__GEN_52);
  assign sv_ref w_specCore_io_now_reg_21 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_85 : sv_ref w__GEN_53);
  assign sv_ref w_specCore_io_now_reg_22 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_86 : sv_ref w__GEN_54);
  assign sv_ref w_specCore_io_now_reg_23 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_87 : sv_ref w__GEN_55);
  assign sv_ref w_specCore_io_now_reg_24 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_88 : sv_ref w__GEN_56);
  assign sv_ref w_specCore_io_now_reg_25 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_89 : sv_ref w__GEN_57);
  assign sv_ref w_specCore_io_now_reg_26 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_90 : sv_ref w__GEN_58);
  assign sv_ref w_specCore_io_now_reg_27 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_91 : sv_ref w__GEN_59);
  assign sv_ref w_specCore_io_now_reg_28 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_92 : sv_ref w__GEN_60);
  assign sv_ref w_specCore_io_now_reg_29 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_93 : sv_ref w__GEN_61);
  assign sv_ref w_specCore_io_now_reg_30 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_94 : sv_ref w__GEN_62);
  assign sv_ref w_specCore_io_now_reg_31 = (sv_ref w_specCore_io_commit_readRs2 ? sv_ref w__GEN_95 : sv_ref w__GEN_63);
  assign sv_ref w_specCore_io_now_privilege_mode = sv_ref w_io_privilege_mode;
  assign sv_ref w_specCore_io_now_privilege_csr_mvendorid = sv_ref w_io_privilege_csr_mvendorid;
  assign sv_ref w_specCore_io_now_privilege_csr_marchid = sv_ref w_io_privilege_csr_marchid;
  assign sv_ref w_specCore_io_now_privilege_csr_mimpid = sv_ref w_io_privilege_csr_mimpid;
  assign sv_ref w_specCore_io_now_privilege_csr_mhartid = sv_ref w_io_privilege_csr_mhartid;
  assign sv_ref w_specCore_io_now_privilege_csr_mconfigptr = sv_ref w_io_privilege_csr_mconfigptr;
  assign sv_ref w_specCore_io_now_privilege_csr_mstatus = sv_ref w_io_privilege_csr_mstatus;
  assign sv_ref w_specCore_io_now_privilege_csr_misa = sv_ref w_io_privilege_csr_misa;
  assign sv_ref w_specCore_io_now_privilege_csr_medeleg = sv_ref w_io_privilege_csr_medeleg;
  assign sv_ref w_specCore_io_now_privilege_csr_mideleg = sv_ref w_io_privilege_csr_mideleg;
  assign sv_ref w_specCore_io_now_privilege_csr_mie = sv_ref w_io_privilege_csr_mie;
  assign sv_ref w_specCore_io_now_privilege_csr_mtvec = sv_ref w_io_privilege_csr_mtvec;
  assign sv_ref w_specCore_io_now_privilege_csr_mcounteren = sv_ref w_io_privilege_csr_mcounteren;
  assign sv_ref w_specCore_io_now_privilege_csr_mstatush = sv_ref w_io_privilege_csr_mstatush;
  assign sv_ref w_specCore_io_now_privilege_csr_mscratch = sv_ref w_io_privilege_csr_mscratch;
  assign sv_ref w_specCore_io_now_privilege_csr_mepc = sv_ref w_io_privilege_csr_mepc;
].
Definition items_12 : @VModuleItems nat := #[ native_items
  assign sv_ref w_specCore_io_now_privilege_csr_mcause = sv_ref w_io_privilege_csr_mcause;
  assign sv_ref w_specCore_io_now_privilege_csr_mip = sv_ref w_io_privilege_csr_mip;
  assign sv_ref w_specCore_io_now_privilege_csr_mtval = sv_ref w_io_privilege_csr_mtval;
  assign sv_ref w_specCore_io_now_privilege_csr_menvcfg = sv_ref w_io_privilege_csr_menvcfg;
  assign sv_ref w_specCore_io_now_privilege_csr_menvcfgh = sv_ref w_io_privilege_csr_menvcfgh;
  assign sv_ref w_specCore_io_now_privilege_csr_mseccfg = sv_ref w_io_privilege_csr_mseccfg;
  assign sv_ref w_specCore_io_now_privilege_csr_mseccfgh = sv_ref w_io_privilege_csr_mseccfgh;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpcfg_0 = sv_ref w_io_privilege_csr_pmpcfg_0;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpcfg_1 = sv_ref w_io_privilege_csr_pmpcfg_1;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpcfg_2 = sv_ref w_io_privilege_csr_pmpcfg_2;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpcfg_3 = sv_ref w_io_privilege_csr_pmpcfg_3;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpcfg_4 = sv_ref w_io_privilege_csr_pmpcfg_4;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpcfg_5 = sv_ref w_io_privilege_csr_pmpcfg_5;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpcfg_6 = sv_ref w_io_privilege_csr_pmpcfg_6;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpcfg_7 = sv_ref w_io_privilege_csr_pmpcfg_7;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpcfg_8 = sv_ref w_io_privilege_csr_pmpcfg_8;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpcfg_9 = sv_ref w_io_privilege_csr_pmpcfg_9;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpcfg_10 = sv_ref w_io_privilege_csr_pmpcfg_10;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpcfg_11 = sv_ref w_io_privilege_csr_pmpcfg_11;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpcfg_12 = sv_ref w_io_privilege_csr_pmpcfg_12;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpcfg_13 = sv_ref w_io_privilege_csr_pmpcfg_13;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpcfg_14 = sv_ref w_io_privilege_csr_pmpcfg_14;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpcfg_15 = sv_ref w_io_privilege_csr_pmpcfg_15;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_0 = sv_ref w_io_privilege_csr_pmpaddr_0;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_1 = sv_ref w_io_privilege_csr_pmpaddr_1;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_2 = sv_ref w_io_privilege_csr_pmpaddr_2;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_3 = sv_ref w_io_privilege_csr_pmpaddr_3;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_4 = sv_ref w_io_privilege_csr_pmpaddr_4;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_5 = sv_ref w_io_privilege_csr_pmpaddr_5;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_6 = sv_ref w_io_privilege_csr_pmpaddr_6;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_7 = sv_ref w_io_privilege_csr_pmpaddr_7;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_8 = sv_ref w_io_privilege_csr_pmpaddr_8;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_9 = sv_ref w_io_privilege_csr_pmpaddr_9;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_10 = sv_ref w_io_privilege_csr_pmpaddr_10;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_11 = sv_ref w_io_privilege_csr_pmpaddr_11;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_12 = sv_ref w_io_privilege_csr_pmpaddr_12;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_13 = sv_ref w_io_privilege_csr_pmpaddr_13;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_14 = sv_ref w_io_privilege_csr_pmpaddr_14;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_15 = sv_ref w_io_privilege_csr_pmpaddr_15;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_16 = sv_ref w_io_privilege_csr_pmpaddr_16;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_17 = sv_ref w_io_privilege_csr_pmpaddr_17;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_18 = sv_ref w_io_privilege_csr_pmpaddr_18;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_19 = sv_ref w_io_privilege_csr_pmpaddr_19;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_20 = sv_ref w_io_privilege_csr_pmpaddr_20;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_21 = sv_ref w_io_privilege_csr_pmpaddr_21;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_22 = sv_ref w_io_privilege_csr_pmpaddr_22;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_23 = sv_ref w_io_privilege_csr_pmpaddr_23;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_24 = sv_ref w_io_privilege_csr_pmpaddr_24;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_25 = sv_ref w_io_privilege_csr_pmpaddr_25;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_26 = sv_ref w_io_privilege_csr_pmpaddr_26;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_27 = sv_ref w_io_privilege_csr_pmpaddr_27;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_28 = sv_ref w_io_privilege_csr_pmpaddr_28;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_29 = sv_ref w_io_privilege_csr_pmpaddr_29;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_30 = sv_ref w_io_privilege_csr_pmpaddr_30;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_31 = sv_ref w_io_privilege_csr_pmpaddr_31;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_32 = sv_ref w_io_privilege_csr_pmpaddr_32;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_33 = sv_ref w_io_privilege_csr_pmpaddr_33;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_34 = sv_ref w_io_privilege_csr_pmpaddr_34;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_35 = sv_ref w_io_privilege_csr_pmpaddr_35;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_36 = sv_ref w_io_privilege_csr_pmpaddr_36;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_37 = sv_ref w_io_privilege_csr_pmpaddr_37;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_38 = sv_ref w_io_privilege_csr_pmpaddr_38;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_39 = sv_ref w_io_privilege_csr_pmpaddr_39;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_40 = sv_ref w_io_privilege_csr_pmpaddr_40;
].
Definition items_13 : @VModuleItems nat := #[ native_items
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_41 = sv_ref w_io_privilege_csr_pmpaddr_41;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_42 = sv_ref w_io_privilege_csr_pmpaddr_42;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_43 = sv_ref w_io_privilege_csr_pmpaddr_43;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_44 = sv_ref w_io_privilege_csr_pmpaddr_44;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_45 = sv_ref w_io_privilege_csr_pmpaddr_45;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_46 = sv_ref w_io_privilege_csr_pmpaddr_46;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_47 = sv_ref w_io_privilege_csr_pmpaddr_47;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_48 = sv_ref w_io_privilege_csr_pmpaddr_48;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_49 = sv_ref w_io_privilege_csr_pmpaddr_49;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_50 = sv_ref w_io_privilege_csr_pmpaddr_50;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_51 = sv_ref w_io_privilege_csr_pmpaddr_51;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_52 = sv_ref w_io_privilege_csr_pmpaddr_52;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_53 = sv_ref w_io_privilege_csr_pmpaddr_53;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_54 = sv_ref w_io_privilege_csr_pmpaddr_54;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_55 = sv_ref w_io_privilege_csr_pmpaddr_55;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_56 = sv_ref w_io_privilege_csr_pmpaddr_56;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_57 = sv_ref w_io_privilege_csr_pmpaddr_57;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_58 = sv_ref w_io_privilege_csr_pmpaddr_58;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_59 = sv_ref w_io_privilege_csr_pmpaddr_59;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_60 = sv_ref w_io_privilege_csr_pmpaddr_60;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_61 = sv_ref w_io_privilege_csr_pmpaddr_61;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_62 = sv_ref w_io_privilege_csr_pmpaddr_62;
  assign sv_ref w_specCore_io_now_privilege_csr_pmpaddr_63 = sv_ref w_io_privilege_csr_pmpaddr_63;
  assign sv_ref w_specCore_io_now_privilege_csr_mcycle = sv_ref w_io_privilege_csr_mcycle;
  assign sv_ref w_specCore_io_now_privilege_csr_minstret = sv_ref w_io_privilege_csr_minstret;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_0 = sv_ref w_io_privilege_csr_mhpmcounter_0;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_1 = sv_ref w_io_privilege_csr_mhpmcounter_1;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_2 = sv_ref w_io_privilege_csr_mhpmcounter_2;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_3 = sv_ref w_io_privilege_csr_mhpmcounter_3;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_4 = sv_ref w_io_privilege_csr_mhpmcounter_4;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_5 = sv_ref w_io_privilege_csr_mhpmcounter_5;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_6 = sv_ref w_io_privilege_csr_mhpmcounter_6;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_7 = sv_ref w_io_privilege_csr_mhpmcounter_7;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_8 = sv_ref w_io_privilege_csr_mhpmcounter_8;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_9 = sv_ref w_io_privilege_csr_mhpmcounter_9;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_10 = sv_ref w_io_privilege_csr_mhpmcounter_10;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_11 = sv_ref w_io_privilege_csr_mhpmcounter_11;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_12 = sv_ref w_io_privilege_csr_mhpmcounter_12;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_13 = sv_ref w_io_privilege_csr_mhpmcounter_13;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_14 = sv_ref w_io_privilege_csr_mhpmcounter_14;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_15 = sv_ref w_io_privilege_csr_mhpmcounter_15;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_16 = sv_ref w_io_privilege_csr_mhpmcounter_16;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_17 = sv_ref w_io_privilege_csr_mhpmcounter_17;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_18 = sv_ref w_io_privilege_csr_mhpmcounter_18;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_19 = sv_ref w_io_privilege_csr_mhpmcounter_19;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_20 = sv_ref w_io_privilege_csr_mhpmcounter_20;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_21 = sv_ref w_io_privilege_csr_mhpmcounter_21;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_22 = sv_ref w_io_privilege_csr_mhpmcounter_22;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_23 = sv_ref w_io_privilege_csr_mhpmcounter_23;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_24 = sv_ref w_io_privilege_csr_mhpmcounter_24;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_25 = sv_ref w_io_privilege_csr_mhpmcounter_25;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_26 = sv_ref w_io_privilege_csr_mhpmcounter_26;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_27 = sv_ref w_io_privilege_csr_mhpmcounter_27;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_28 = sv_ref w_io_privilege_csr_mhpmcounter_28;
  assign sv_ref w_specCore_io_now_privilege_csr_mcycleh = sv_ref w_io_privilege_csr_mcycleh;
  assign sv_ref w_specCore_io_now_privilege_csr_minstreth = sv_ref w_io_privilege_csr_minstreth;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_0 = sv_ref w_io_privilege_csr_mhpmcounterh_0;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_1 = sv_ref w_io_privilege_csr_mhpmcounterh_1;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_2 = sv_ref w_io_privilege_csr_mhpmcounterh_2;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_3 = sv_ref w_io_privilege_csr_mhpmcounterh_3;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_4 = sv_ref w_io_privilege_csr_mhpmcounterh_4;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_5 = sv_ref w_io_privilege_csr_mhpmcounterh_5;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_6 = sv_ref w_io_privilege_csr_mhpmcounterh_6;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_7 = sv_ref w_io_privilege_csr_mhpmcounterh_7;
].
Definition items_14 : @VModuleItems nat := #[ native_items
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_8 = sv_ref w_io_privilege_csr_mhpmcounterh_8;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_9 = sv_ref w_io_privilege_csr_mhpmcounterh_9;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_10 = sv_ref w_io_privilege_csr_mhpmcounterh_10;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_11 = sv_ref w_io_privilege_csr_mhpmcounterh_11;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_12 = sv_ref w_io_privilege_csr_mhpmcounterh_12;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_13 = sv_ref w_io_privilege_csr_mhpmcounterh_13;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_14 = sv_ref w_io_privilege_csr_mhpmcounterh_14;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_15 = sv_ref w_io_privilege_csr_mhpmcounterh_15;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_16 = sv_ref w_io_privilege_csr_mhpmcounterh_16;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_17 = sv_ref w_io_privilege_csr_mhpmcounterh_17;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_18 = sv_ref w_io_privilege_csr_mhpmcounterh_18;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_19 = sv_ref w_io_privilege_csr_mhpmcounterh_19;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_20 = sv_ref w_io_privilege_csr_mhpmcounterh_20;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_21 = sv_ref w_io_privilege_csr_mhpmcounterh_21;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_22 = sv_ref w_io_privilege_csr_mhpmcounterh_22;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_23 = sv_ref w_io_privilege_csr_mhpmcounterh_23;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_24 = sv_ref w_io_privilege_csr_mhpmcounterh_24;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_25 = sv_ref w_io_privilege_csr_mhpmcounterh_25;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_26 = sv_ref w_io_privilege_csr_mhpmcounterh_26;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_27 = sv_ref w_io_privilege_csr_mhpmcounterh_27;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_28 = sv_ref w_io_privilege_csr_mhpmcounterh_28;
  assign sv_ref w_specCore_io_now_privilege_csr_mcountinhibit = sv_ref w_io_privilege_csr_mcountinhibit;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_0 = sv_ref w_io_privilege_csr_mhpmevent_0;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_1 = sv_ref w_io_privilege_csr_mhpmevent_1;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_2 = sv_ref w_io_privilege_csr_mhpmevent_2;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_3 = sv_ref w_io_privilege_csr_mhpmevent_3;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_4 = sv_ref w_io_privilege_csr_mhpmevent_4;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_5 = sv_ref w_io_privilege_csr_mhpmevent_5;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_6 = sv_ref w_io_privilege_csr_mhpmevent_6;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_7 = sv_ref w_io_privilege_csr_mhpmevent_7;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_8 = sv_ref w_io_privilege_csr_mhpmevent_8;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_9 = sv_ref w_io_privilege_csr_mhpmevent_9;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_10 = sv_ref w_io_privilege_csr_mhpmevent_10;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_11 = sv_ref w_io_privilege_csr_mhpmevent_11;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_12 = sv_ref w_io_privilege_csr_mhpmevent_12;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_13 = sv_ref w_io_privilege_csr_mhpmevent_13;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_14 = sv_ref w_io_privilege_csr_mhpmevent_14;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_15 = sv_ref w_io_privilege_csr_mhpmevent_15;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_16 = sv_ref w_io_privilege_csr_mhpmevent_16;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_17 = sv_ref w_io_privilege_csr_mhpmevent_17;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_18 = sv_ref w_io_privilege_csr_mhpmevent_18;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_19 = sv_ref w_io_privilege_csr_mhpmevent_19;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_20 = sv_ref w_io_privilege_csr_mhpmevent_20;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_21 = sv_ref w_io_privilege_csr_mhpmevent_21;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_22 = sv_ref w_io_privilege_csr_mhpmevent_22;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_23 = sv_ref w_io_privilege_csr_mhpmevent_23;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_24 = sv_ref w_io_privilege_csr_mhpmevent_24;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_25 = sv_ref w_io_privilege_csr_mhpmevent_25;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_26 = sv_ref w_io_privilege_csr_mhpmevent_26;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_27 = sv_ref w_io_privilege_csr_mhpmevent_27;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmevent_28 = sv_ref w_io_privilege_csr_mhpmevent_28;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_0 = sv_ref w_io_privilege_csr_mhpmeventh_0;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_1 = sv_ref w_io_privilege_csr_mhpmeventh_1;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_2 = sv_ref w_io_privilege_csr_mhpmeventh_2;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_3 = sv_ref w_io_privilege_csr_mhpmeventh_3;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_4 = sv_ref w_io_privilege_csr_mhpmeventh_4;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_5 = sv_ref w_io_privilege_csr_mhpmeventh_5;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_6 = sv_ref w_io_privilege_csr_mhpmeventh_6;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_7 = sv_ref w_io_privilege_csr_mhpmeventh_7;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_8 = sv_ref w_io_privilege_csr_mhpmeventh_8;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_9 = sv_ref w_io_privilege_csr_mhpmeventh_9;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_10 = sv_ref w_io_privilege_csr_mhpmeventh_10;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_11 = sv_ref w_io_privilege_csr_mhpmeventh_11;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_12 = sv_ref w_io_privilege_csr_mhpmeventh_12;
].
Definition items_15 : @VModuleItems nat := #[ native_items
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_13 = sv_ref w_io_privilege_csr_mhpmeventh_13;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_14 = sv_ref w_io_privilege_csr_mhpmeventh_14;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_15 = sv_ref w_io_privilege_csr_mhpmeventh_15;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_16 = sv_ref w_io_privilege_csr_mhpmeventh_16;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_17 = sv_ref w_io_privilege_csr_mhpmeventh_17;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_18 = sv_ref w_io_privilege_csr_mhpmeventh_18;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_19 = sv_ref w_io_privilege_csr_mhpmeventh_19;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_20 = sv_ref w_io_privilege_csr_mhpmeventh_20;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_21 = sv_ref w_io_privilege_csr_mhpmeventh_21;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_22 = sv_ref w_io_privilege_csr_mhpmeventh_22;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_23 = sv_ref w_io_privilege_csr_mhpmeventh_23;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_24 = sv_ref w_io_privilege_csr_mhpmeventh_24;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_25 = sv_ref w_io_privilege_csr_mhpmeventh_25;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_26 = sv_ref w_io_privilege_csr_mhpmeventh_26;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_27 = sv_ref w_io_privilege_csr_mhpmeventh_27;
  assign sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_28 = sv_ref w_io_privilege_csr_mhpmeventh_28;
  assign sv_ref w_specCore_io_now_privilege_csr_stvec = sv_ref w_io_privilege_csr_stvec;
  assign sv_ref w_specCore_io_now_privilege_csr_scounteren = sv_ref w_io_privilege_csr_scounteren;
  assign sv_ref w_specCore_io_now_privilege_csr_senvcfg = sv_ref w_io_privilege_csr_senvcfg;
  assign sv_ref w_specCore_io_now_privilege_csr_scountinhibit = sv_ref w_io_privilege_csr_scountinhibit;
  assign sv_ref w_specCore_io_now_privilege_csr_sscratch = sv_ref w_io_privilege_csr_sscratch;
  assign sv_ref w_specCore_io_now_privilege_csr_sepc = sv_ref w_io_privilege_csr_sepc;
  assign sv_ref w_specCore_io_now_privilege_csr_scause = sv_ref w_io_privilege_csr_scause;
  assign sv_ref w_specCore_io_now_privilege_csr_stval = sv_ref w_io_privilege_csr_stval;
  assign sv_ref w_specCore_io_now_privilege_csr_satp = sv_ref w_io_privilege_csr_satp;
  assign sv_ref w_specCore_io_now_privilege_csr_stimecmp = sv_ref w_io_privilege_csr_stimecmp;
  assign sv_ref w_specCore_io_now_privilege_csr_stimecmph = sv_ref w_io_privilege_csr_stimecmph;
  always_ff @(posedge sv_ref w_clock)
    begin
    end
  always_ff @(posedge sv_ref w_clock)
    begin
      if ((sv_ref w__checkInst_T & (~sv_ref w_reset)))
        begin end
      if ((sv_ref w__checkInst_T & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w__checkInst_T_20 & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w__checkInst_T_20 & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w__checkInst_T_28 & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w__checkInst_T_28 & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w__checkInst_T_44 & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w__checkInst_T_44 & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w__checkInst_T_52 & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w__checkInst_T_52 & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if (((sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_fetchValid) & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if (((sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_fence_translation) & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w__GEN_178 & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w__GEN_178 & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if (((sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_mem_read_valid) & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w__GEN_189 & sv_ref w__checkInst_T_4))
        begin end
      if (((sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_mem_write_valid) & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w__GEN_195 & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w__GEN_195 & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if ((((sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_commit_readRs1) & sv_ref w__T_183) & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w__GEN_242 & sv_ref w__checkInst_T_4))
        begin end
      if ((((sv_ref w_io_instCommit_valid & sv_ref w_specCore_io_commit_readRs2) & sv_ref w__T_192) & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w__GEN_250 & sv_ref w__checkInst_T_4))
        begin end
      if (((sv_ref w_io_instCommit_valid & sv_ref w__T_203) & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w_io_instCommit_valid & sv_ref w__checkInst_T_4))
        begin end
      if (((sv_ref w_io_instCommit_valid & sv_ref w_specWrite) & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w__GEN_262 & sv_ref w__checkInst_T_4))
        begin end
      if ((sv_ref w__GEN_262 & sv_ref w__checkInst_T_4))
        begin end
    end
  RiscvTrans specCore(.io_valid(sv_ref w_specCore_io_valid),
    .io_irqLines(sv_ref w_specCore_io_irqLines),
    .io_iFetchpc(sv_ref w_specCore_io_iFetchpc),
    .io_fetch_0_valid(sv_ref w_specCore_io_fetch_0_valid),
    .io_fetch_0_addr(sv_ref w_specCore_io_fetch_0_addr),
    .io_fetch_0_data(sv_ref w_specCore_io_fetch_0_data),
    .io_fetch_0_fault(sv_ref w_specCore_io_fetch_0_fault),
    .io_fetch_1_valid(sv_ref w_specCore_io_fetch_1_valid),
    .io_fetch_1_addr(sv_ref w_specCore_io_fetch_1_addr),
    .io_fetch_1_data(sv_ref w_specCore_io_fetch_1_data),
    .io_fetch_1_fault(sv_ref w_specCore_io_fetch_1_fault),
    .io_fetchValid(sv_ref w_specCore_io_fetchValid),
    .io_event_intrNO(sv_ref w_specCore_io_event_intrNO),
    .io_mem_read_valid(sv_ref w_specCore_io_mem_read_valid),
    .io_mem_read_addr(sv_ref w_specCore_io_mem_read_addr),
    .io_mem_read_memWidth(sv_ref w_specCore_io_mem_read_memWidth),
    .io_mem_read_data(sv_ref w_specCore_io_mem_read_data),
    .io_mem_write_valid(sv_ref w_specCore_io_mem_write_valid),
    .io_mem_write_addr(sv_ref w_specCore_io_mem_write_addr),
    .io_mem_write_memWidth(sv_ref w_specCore_io_mem_write_memWidth),
    .io_mem_write_data(sv_ref w_specCore_io_mem_write_data),
    .io_fence_order(sv_ref w_specCore_io_fence_order),
    .io_fence_instruction(sv_ref w_specCore_io_fence_instruction),
    .io_fence_translation(sv_ref w_specCore_io_fence_translation),
    .io_fence_allVA(sv_ref w_specCore_io_fence_allVA),
    .io_fence_allASID(sv_ref w_specCore_io_fence_allASID),
    .io_fence_vpn(sv_ref w_specCore_io_fence_vpn),
    .io_fence_asid(sv_ref w_specCore_io_fence_asid),
    .io_tlb_Anotherread_1_valid(sv_ref w_specCore_io_tlb_Anotherread_1_valid),
    .io_tlb_Anotherread_1_addr(sv_ref w_specCore_io_tlb_Anotherread_1_addr),
    .io_tlb_Anotherread_1_data(sv_ref w_specCore_io_tlb_Anotherread_1_data),
    .io_tlb_Anotherread_2_valid(sv_ref w_specCore_io_tlb_Anotherread_2_valid),
    .io_tlb_Anotherread_2_addr(sv_ref w_specCore_io_tlb_Anotherread_2_addr),
    .io_tlb_Anotherread_2_data(sv_ref w_specCore_io_tlb_Anotherread_2_data),
    .io_tlb_Anotherread_4_valid(sv_ref w_specCore_io_tlb_Anotherread_4_valid),
    .io_tlb_Anotherread_4_addr(sv_ref w_specCore_io_tlb_Anotherread_4_addr),
    .io_tlb_Anotherread_4_data(sv_ref w_specCore_io_tlb_Anotherread_4_data),
    .io_tlb_Anotherread_5_valid(sv_ref w_specCore_io_tlb_Anotherread_5_valid),
    .io_tlb_Anotherread_5_addr(sv_ref w_specCore_io_tlb_Anotherread_5_addr),
    .io_tlb_Anotherread_5_data(sv_ref w_specCore_io_tlb_Anotherread_5_data),
    .io_now_pc(sv_ref w_specCore_io_now_pc),
    .io_now_reg_1(sv_ref w_specCore_io_now_reg_1),
    .io_now_reg_2(sv_ref w_specCore_io_now_reg_2),
    .io_now_reg_3(sv_ref w_specCore_io_now_reg_3),
    .io_now_reg_4(sv_ref w_specCore_io_now_reg_4),
    .io_now_reg_5(sv_ref w_specCore_io_now_reg_5),
    .io_now_reg_6(sv_ref w_specCore_io_now_reg_6),
    .io_now_reg_7(sv_ref w_specCore_io_now_reg_7),
    .io_now_reg_8(sv_ref w_specCore_io_now_reg_8),
    .io_now_reg_9(sv_ref w_specCore_io_now_reg_9),
    .io_now_reg_10(sv_ref w_specCore_io_now_reg_10),
    .io_now_reg_11(sv_ref w_specCore_io_now_reg_11),
    .io_now_reg_12(sv_ref w_specCore_io_now_reg_12),
    .io_now_reg_13(sv_ref w_specCore_io_now_reg_13),
    .io_now_reg_14(sv_ref w_specCore_io_now_reg_14),
    .io_now_reg_15(sv_ref w_specCore_io_now_reg_15),
    .io_now_reg_16(sv_ref w_specCore_io_now_reg_16),
    .io_now_reg_17(sv_ref w_specCore_io_now_reg_17),
    .io_now_reg_18(sv_ref w_specCore_io_now_reg_18),
    .io_now_reg_19(sv_ref w_specCore_io_now_reg_19),
    .io_now_reg_20(sv_ref w_specCore_io_now_reg_20),
    .io_now_reg_21(sv_ref w_specCore_io_now_reg_21),
    .io_now_reg_22(sv_ref w_specCore_io_now_reg_22),
    .io_now_reg_23(sv_ref w_specCore_io_now_reg_23),
    .io_now_reg_24(sv_ref w_specCore_io_now_reg_24),
    .io_now_reg_25(sv_ref w_specCore_io_now_reg_25),
    .io_now_reg_26(sv_ref w_specCore_io_now_reg_26),
    .io_now_reg_27(sv_ref w_specCore_io_now_reg_27),
    .io_now_reg_28(sv_ref w_specCore_io_now_reg_28),
    .io_now_reg_29(sv_ref w_specCore_io_now_reg_29),
    .io_now_reg_30(sv_ref w_specCore_io_now_reg_30),
    .io_now_reg_31(sv_ref w_specCore_io_now_reg_31),
    .io_now_privilege_mode(sv_ref w_specCore_io_now_privilege_mode),
    .io_now_privilege_csr_mvendorid(sv_ref w_specCore_io_now_privilege_csr_mvendorid),
    .io_now_privilege_csr_marchid(sv_ref w_specCore_io_now_privilege_csr_marchid),
    .io_now_privilege_csr_mimpid(sv_ref w_specCore_io_now_privilege_csr_mimpid),
    .io_now_privilege_csr_mhartid(sv_ref w_specCore_io_now_privilege_csr_mhartid),
    .io_now_privilege_csr_mconfigptr(sv_ref w_specCore_io_now_privilege_csr_mconfigptr),
    .io_now_privilege_csr_mstatus(sv_ref w_specCore_io_now_privilege_csr_mstatus),
    .io_now_privilege_csr_misa(sv_ref w_specCore_io_now_privilege_csr_misa),
    .io_now_privilege_csr_medeleg(sv_ref w_specCore_io_now_privilege_csr_medeleg),
    .io_now_privilege_csr_mideleg(sv_ref w_specCore_io_now_privilege_csr_mideleg),
    .io_now_privilege_csr_mie(sv_ref w_specCore_io_now_privilege_csr_mie),
    .io_now_privilege_csr_mtvec(sv_ref w_specCore_io_now_privilege_csr_mtvec),
    .io_now_privilege_csr_mcounteren(sv_ref w_specCore_io_now_privilege_csr_mcounteren),
    .io_now_privilege_csr_mstatush(sv_ref w_specCore_io_now_privilege_csr_mstatush),
    .io_now_privilege_csr_mscratch(sv_ref w_specCore_io_now_privilege_csr_mscratch),
    .io_now_privilege_csr_mepc(sv_ref w_specCore_io_now_privilege_csr_mepc),
    .io_now_privilege_csr_mcause(sv_ref w_specCore_io_now_privilege_csr_mcause),
    .io_now_privilege_csr_mip(sv_ref w_specCore_io_now_privilege_csr_mip),
    .io_now_privilege_csr_mtval(sv_ref w_specCore_io_now_privilege_csr_mtval),
    .io_now_privilege_csr_menvcfg(sv_ref w_specCore_io_now_privilege_csr_menvcfg),
    .io_now_privilege_csr_menvcfgh(sv_ref w_specCore_io_now_privilege_csr_menvcfgh),
    .io_now_privilege_csr_mseccfg(sv_ref w_specCore_io_now_privilege_csr_mseccfg),
    .io_now_privilege_csr_mseccfgh(sv_ref w_specCore_io_now_privilege_csr_mseccfgh),
    .io_now_privilege_csr_pmpcfg_0(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_0),
    .io_now_privilege_csr_pmpcfg_1(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_1),
    .io_now_privilege_csr_pmpcfg_2(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_2),
    .io_now_privilege_csr_pmpcfg_3(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_3),
    .io_now_privilege_csr_pmpcfg_4(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_4),
    .io_now_privilege_csr_pmpcfg_5(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_5),
    .io_now_privilege_csr_pmpcfg_6(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_6),
    .io_now_privilege_csr_pmpcfg_7(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_7),
    .io_now_privilege_csr_pmpcfg_8(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_8),
    .io_now_privilege_csr_pmpcfg_9(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_9),
    .io_now_privilege_csr_pmpcfg_10(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_10),
    .io_now_privilege_csr_pmpcfg_11(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_11),
    .io_now_privilege_csr_pmpcfg_12(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_12),
    .io_now_privilege_csr_pmpcfg_13(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_13),
    .io_now_privilege_csr_pmpcfg_14(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_14),
    .io_now_privilege_csr_pmpcfg_15(sv_ref w_specCore_io_now_privilege_csr_pmpcfg_15),
    .io_now_privilege_csr_pmpaddr_0(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_0),
    .io_now_privilege_csr_pmpaddr_1(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_1),
    .io_now_privilege_csr_pmpaddr_2(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_2),
    .io_now_privilege_csr_pmpaddr_3(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_3),
    .io_now_privilege_csr_pmpaddr_4(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_4),
    .io_now_privilege_csr_pmpaddr_5(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_5),
    .io_now_privilege_csr_pmpaddr_6(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_6),
    .io_now_privilege_csr_pmpaddr_7(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_7),
    .io_now_privilege_csr_pmpaddr_8(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_8),
    .io_now_privilege_csr_pmpaddr_9(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_9),
    .io_now_privilege_csr_pmpaddr_10(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_10),
    .io_now_privilege_csr_pmpaddr_11(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_11),
    .io_now_privilege_csr_pmpaddr_12(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_12),
    .io_now_privilege_csr_pmpaddr_13(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_13),
    .io_now_privilege_csr_pmpaddr_14(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_14),
    .io_now_privilege_csr_pmpaddr_15(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_15),
    .io_now_privilege_csr_pmpaddr_16(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_16),
    .io_now_privilege_csr_pmpaddr_17(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_17),
    .io_now_privilege_csr_pmpaddr_18(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_18),
    .io_now_privilege_csr_pmpaddr_19(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_19),
    .io_now_privilege_csr_pmpaddr_20(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_20),
    .io_now_privilege_csr_pmpaddr_21(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_21),
    .io_now_privilege_csr_pmpaddr_22(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_22),
    .io_now_privilege_csr_pmpaddr_23(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_23),
    .io_now_privilege_csr_pmpaddr_24(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_24),
    .io_now_privilege_csr_pmpaddr_25(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_25),
    .io_now_privilege_csr_pmpaddr_26(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_26),
    .io_now_privilege_csr_pmpaddr_27(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_27),
    .io_now_privilege_csr_pmpaddr_28(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_28),
    .io_now_privilege_csr_pmpaddr_29(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_29),
    .io_now_privilege_csr_pmpaddr_30(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_30),
    .io_now_privilege_csr_pmpaddr_31(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_31),
    .io_now_privilege_csr_pmpaddr_32(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_32),
    .io_now_privilege_csr_pmpaddr_33(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_33),
    .io_now_privilege_csr_pmpaddr_34(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_34),
    .io_now_privilege_csr_pmpaddr_35(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_35),
    .io_now_privilege_csr_pmpaddr_36(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_36),
    .io_now_privilege_csr_pmpaddr_37(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_37),
    .io_now_privilege_csr_pmpaddr_38(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_38),
    .io_now_privilege_csr_pmpaddr_39(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_39),
    .io_now_privilege_csr_pmpaddr_40(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_40),
    .io_now_privilege_csr_pmpaddr_41(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_41),
    .io_now_privilege_csr_pmpaddr_42(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_42),
    .io_now_privilege_csr_pmpaddr_43(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_43),
    .io_now_privilege_csr_pmpaddr_44(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_44),
    .io_now_privilege_csr_pmpaddr_45(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_45),
    .io_now_privilege_csr_pmpaddr_46(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_46),
    .io_now_privilege_csr_pmpaddr_47(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_47),
    .io_now_privilege_csr_pmpaddr_48(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_48),
    .io_now_privilege_csr_pmpaddr_49(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_49),
    .io_now_privilege_csr_pmpaddr_50(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_50),
    .io_now_privilege_csr_pmpaddr_51(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_51),
    .io_now_privilege_csr_pmpaddr_52(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_52),
    .io_now_privilege_csr_pmpaddr_53(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_53),
    .io_now_privilege_csr_pmpaddr_54(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_54),
    .io_now_privilege_csr_pmpaddr_55(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_55),
    .io_now_privilege_csr_pmpaddr_56(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_56),
    .io_now_privilege_csr_pmpaddr_57(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_57),
    .io_now_privilege_csr_pmpaddr_58(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_58),
    .io_now_privilege_csr_pmpaddr_59(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_59),
    .io_now_privilege_csr_pmpaddr_60(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_60),
    .io_now_privilege_csr_pmpaddr_61(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_61),
    .io_now_privilege_csr_pmpaddr_62(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_62),
    .io_now_privilege_csr_pmpaddr_63(sv_ref w_specCore_io_now_privilege_csr_pmpaddr_63),
    .io_now_privilege_csr_mcycle(sv_ref w_specCore_io_now_privilege_csr_mcycle),
    .io_now_privilege_csr_minstret(sv_ref w_specCore_io_now_privilege_csr_minstret),
    .io_now_privilege_csr_mhpmcounter_0(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_0),
    .io_now_privilege_csr_mhpmcounter_1(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_1),
    .io_now_privilege_csr_mhpmcounter_2(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_2),
    .io_now_privilege_csr_mhpmcounter_3(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_3),
    .io_now_privilege_csr_mhpmcounter_4(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_4),
    .io_now_privilege_csr_mhpmcounter_5(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_5),
    .io_now_privilege_csr_mhpmcounter_6(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_6),
    .io_now_privilege_csr_mhpmcounter_7(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_7),
    .io_now_privilege_csr_mhpmcounter_8(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_8),
    .io_now_privilege_csr_mhpmcounter_9(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_9),
    .io_now_privilege_csr_mhpmcounter_10(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_10),
    .io_now_privilege_csr_mhpmcounter_11(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_11),
    .io_now_privilege_csr_mhpmcounter_12(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_12),
    .io_now_privilege_csr_mhpmcounter_13(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_13),
    .io_now_privilege_csr_mhpmcounter_14(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_14),
    .io_now_privilege_csr_mhpmcounter_15(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_15),
    .io_now_privilege_csr_mhpmcounter_16(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_16),
    .io_now_privilege_csr_mhpmcounter_17(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_17),
    .io_now_privilege_csr_mhpmcounter_18(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_18),
    .io_now_privilege_csr_mhpmcounter_19(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_19),
    .io_now_privilege_csr_mhpmcounter_20(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_20),
    .io_now_privilege_csr_mhpmcounter_21(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_21),
    .io_now_privilege_csr_mhpmcounter_22(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_22),
    .io_now_privilege_csr_mhpmcounter_23(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_23),
    .io_now_privilege_csr_mhpmcounter_24(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_24),
    .io_now_privilege_csr_mhpmcounter_25(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_25),
    .io_now_privilege_csr_mhpmcounter_26(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_26),
    .io_now_privilege_csr_mhpmcounter_27(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_27),
    .io_now_privilege_csr_mhpmcounter_28(sv_ref w_specCore_io_now_privilege_csr_mhpmcounter_28),
    .io_now_privilege_csr_mcycleh(sv_ref w_specCore_io_now_privilege_csr_mcycleh),
    .io_now_privilege_csr_minstreth(sv_ref w_specCore_io_now_privilege_csr_minstreth),
    .io_now_privilege_csr_mhpmcounterh_0(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_0),
    .io_now_privilege_csr_mhpmcounterh_1(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_1),
    .io_now_privilege_csr_mhpmcounterh_2(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_2),
    .io_now_privilege_csr_mhpmcounterh_3(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_3),
    .io_now_privilege_csr_mhpmcounterh_4(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_4),
    .io_now_privilege_csr_mhpmcounterh_5(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_5),
    .io_now_privilege_csr_mhpmcounterh_6(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_6),
    .io_now_privilege_csr_mhpmcounterh_7(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_7),
    .io_now_privilege_csr_mhpmcounterh_8(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_8),
    .io_now_privilege_csr_mhpmcounterh_9(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_9),
    .io_now_privilege_csr_mhpmcounterh_10(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_10),
    .io_now_privilege_csr_mhpmcounterh_11(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_11),
    .io_now_privilege_csr_mhpmcounterh_12(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_12),
    .io_now_privilege_csr_mhpmcounterh_13(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_13),
    .io_now_privilege_csr_mhpmcounterh_14(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_14),
    .io_now_privilege_csr_mhpmcounterh_15(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_15),
    .io_now_privilege_csr_mhpmcounterh_16(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_16),
    .io_now_privilege_csr_mhpmcounterh_17(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_17),
    .io_now_privilege_csr_mhpmcounterh_18(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_18),
    .io_now_privilege_csr_mhpmcounterh_19(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_19),
    .io_now_privilege_csr_mhpmcounterh_20(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_20),
    .io_now_privilege_csr_mhpmcounterh_21(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_21),
    .io_now_privilege_csr_mhpmcounterh_22(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_22),
    .io_now_privilege_csr_mhpmcounterh_23(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_23),
    .io_now_privilege_csr_mhpmcounterh_24(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_24),
    .io_now_privilege_csr_mhpmcounterh_25(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_25),
    .io_now_privilege_csr_mhpmcounterh_26(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_26),
    .io_now_privilege_csr_mhpmcounterh_27(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_27),
    .io_now_privilege_csr_mhpmcounterh_28(sv_ref w_specCore_io_now_privilege_csr_mhpmcounterh_28),
    .io_now_privilege_csr_mcountinhibit(sv_ref w_specCore_io_now_privilege_csr_mcountinhibit),
    .io_now_privilege_csr_mhpmevent_0(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_0),
    .io_now_privilege_csr_mhpmevent_1(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_1),
    .io_now_privilege_csr_mhpmevent_2(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_2),
    .io_now_privilege_csr_mhpmevent_3(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_3),
    .io_now_privilege_csr_mhpmevent_4(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_4),
    .io_now_privilege_csr_mhpmevent_5(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_5),
    .io_now_privilege_csr_mhpmevent_6(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_6),
    .io_now_privilege_csr_mhpmevent_7(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_7),
    .io_now_privilege_csr_mhpmevent_8(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_8),
    .io_now_privilege_csr_mhpmevent_9(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_9),
    .io_now_privilege_csr_mhpmevent_10(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_10),
    .io_now_privilege_csr_mhpmevent_11(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_11),
    .io_now_privilege_csr_mhpmevent_12(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_12),
    .io_now_privilege_csr_mhpmevent_13(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_13),
    .io_now_privilege_csr_mhpmevent_14(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_14),
    .io_now_privilege_csr_mhpmevent_15(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_15),
    .io_now_privilege_csr_mhpmevent_16(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_16),
    .io_now_privilege_csr_mhpmevent_17(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_17),
    .io_now_privilege_csr_mhpmevent_18(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_18),
    .io_now_privilege_csr_mhpmevent_19(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_19),
    .io_now_privilege_csr_mhpmevent_20(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_20),
    .io_now_privilege_csr_mhpmevent_21(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_21),
    .io_now_privilege_csr_mhpmevent_22(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_22),
    .io_now_privilege_csr_mhpmevent_23(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_23),
    .io_now_privilege_csr_mhpmevent_24(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_24),
    .io_now_privilege_csr_mhpmevent_25(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_25),
    .io_now_privilege_csr_mhpmevent_26(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_26),
    .io_now_privilege_csr_mhpmevent_27(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_27),
    .io_now_privilege_csr_mhpmevent_28(sv_ref w_specCore_io_now_privilege_csr_mhpmevent_28),
    .io_now_privilege_csr_mhpmeventh_0(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_0),
    .io_now_privilege_csr_mhpmeventh_1(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_1),
    .io_now_privilege_csr_mhpmeventh_2(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_2),
    .io_now_privilege_csr_mhpmeventh_3(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_3),
    .io_now_privilege_csr_mhpmeventh_4(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_4),
    .io_now_privilege_csr_mhpmeventh_5(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_5),
    .io_now_privilege_csr_mhpmeventh_6(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_6),
    .io_now_privilege_csr_mhpmeventh_7(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_7),
    .io_now_privilege_csr_mhpmeventh_8(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_8),
    .io_now_privilege_csr_mhpmeventh_9(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_9),
    .io_now_privilege_csr_mhpmeventh_10(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_10),
    .io_now_privilege_csr_mhpmeventh_11(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_11),
    .io_now_privilege_csr_mhpmeventh_12(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_12),
    .io_now_privilege_csr_mhpmeventh_13(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_13),
    .io_now_privilege_csr_mhpmeventh_14(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_14),
    .io_now_privilege_csr_mhpmeventh_15(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_15),
    .io_now_privilege_csr_mhpmeventh_16(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_16),
    .io_now_privilege_csr_mhpmeventh_17(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_17),
    .io_now_privilege_csr_mhpmeventh_18(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_18),
    .io_now_privilege_csr_mhpmeventh_19(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_19),
    .io_now_privilege_csr_mhpmeventh_20(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_20),
    .io_now_privilege_csr_mhpmeventh_21(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_21),
    .io_now_privilege_csr_mhpmeventh_22(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_22),
    .io_now_privilege_csr_mhpmeventh_23(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_23),
    .io_now_privilege_csr_mhpmeventh_24(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_24),
    .io_now_privilege_csr_mhpmeventh_25(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_25),
    .io_now_privilege_csr_mhpmeventh_26(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_26),
    .io_now_privilege_csr_mhpmeventh_27(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_27),
    .io_now_privilege_csr_mhpmeventh_28(sv_ref w_specCore_io_now_privilege_csr_mhpmeventh_28),
    .io_now_privilege_csr_stvec(sv_ref w_specCore_io_now_privilege_csr_stvec),
    .io_now_privilege_csr_scounteren(sv_ref w_specCore_io_now_privilege_csr_scounteren),
    .io_now_privilege_csr_senvcfg(sv_ref w_specCore_io_now_privilege_csr_senvcfg),
    .io_now_privilege_csr_scountinhibit(sv_ref w_specCore_io_now_privilege_csr_scountinhibit),
    .io_now_privilege_csr_sscratch(sv_ref w_specCore_io_now_privilege_csr_sscratch),
    .io_now_privilege_csr_sepc(sv_ref w_specCore_io_now_privilege_csr_sepc),
    .io_now_privilege_csr_scause(sv_ref w_specCore_io_now_privilege_csr_scause),
    .io_now_privilege_csr_stval(sv_ref w_specCore_io_now_privilege_csr_stval),
    .io_now_privilege_csr_satp(sv_ref w_specCore_io_now_privilege_csr_satp),
    .io_now_privilege_csr_stimecmp(sv_ref w_specCore_io_now_privilege_csr_stimecmp),
    .io_now_privilege_csr_stimecmph(sv_ref w_specCore_io_now_privilege_csr_stimecmph),
    .io_next_pc(sv_ref w_specCore_io_next_pc),
    .io_next_reg_0(sv_ref w_specCore_io_next_reg_0),
    .io_next_reg_1(sv_ref w_specCore_io_next_reg_1),
    .io_next_reg_2(sv_ref w_specCore_io_next_reg_2),
    .io_next_reg_3(sv_ref w_specCore_io_next_reg_3),
    .io_next_reg_4(sv_ref w_specCore_io_next_reg_4),
    .io_next_reg_5(sv_ref w_specCore_io_next_reg_5),
    .io_next_reg_6(sv_ref w_specCore_io_next_reg_6),
    .io_next_reg_7(sv_ref w_specCore_io_next_reg_7),
    .io_next_reg_8(sv_ref w_specCore_io_next_reg_8),
    .io_next_reg_9(sv_ref w_specCore_io_next_reg_9),
    .io_next_reg_10(sv_ref w_specCore_io_next_reg_10),
    .io_next_reg_11(sv_ref w_specCore_io_next_reg_11),
    .io_next_reg_12(sv_ref w_specCore_io_next_reg_12),
    .io_next_reg_13(sv_ref w_specCore_io_next_reg_13),
    .io_next_reg_14(sv_ref w_specCore_io_next_reg_14),
    .io_next_reg_15(sv_ref w_specCore_io_next_reg_15),
    .io_next_reg_16(sv_ref w_specCore_io_next_reg_16),
    .io_next_reg_17(sv_ref w_specCore_io_next_reg_17),
    .io_next_reg_18(sv_ref w_specCore_io_next_reg_18),
    .io_next_reg_19(sv_ref w_specCore_io_next_reg_19),
    .io_next_reg_20(sv_ref w_specCore_io_next_reg_20),
    .io_next_reg_21(sv_ref w_specCore_io_next_reg_21),
    .io_next_reg_22(sv_ref w_specCore_io_next_reg_22),
    .io_next_reg_23(sv_ref w_specCore_io_next_reg_23),
    .io_next_reg_24(sv_ref w_specCore_io_next_reg_24),
    .io_next_reg_25(sv_ref w_specCore_io_next_reg_25),
    .io_next_reg_26(sv_ref w_specCore_io_next_reg_26),
    .io_next_reg_27(sv_ref w_specCore_io_next_reg_27),
    .io_next_reg_28(sv_ref w_specCore_io_next_reg_28),
    .io_next_reg_29(sv_ref w_specCore_io_next_reg_29),
    .io_next_reg_30(sv_ref w_specCore_io_next_reg_30),
    .io_next_reg_31(sv_ref w_specCore_io_next_reg_31),
    .io_next_privilege_mode(sv_ref w_specCore_io_next_privilege_mode),
    .io_next_privilege_csr_mvendorid(sv_ref w_specCore_io_next_privilege_csr_mvendorid),
    .io_next_privilege_csr_marchid(sv_ref w_specCore_io_next_privilege_csr_marchid),
    .io_next_privilege_csr_mimpid(sv_ref w_specCore_io_next_privilege_csr_mimpid),
    .io_next_privilege_csr_mhartid(sv_ref w_specCore_io_next_privilege_csr_mhartid),
    .io_next_privilege_csr_mstatus(sv_ref w_specCore_io_next_privilege_csr_mstatus),
    .io_next_privilege_csr_misa(sv_ref w_specCore_io_next_privilege_csr_misa),
    .io_next_privilege_csr_medeleg(sv_ref w_specCore_io_next_privilege_csr_medeleg),
    .io_next_privilege_csr_mideleg(sv_ref w_specCore_io_next_privilege_csr_mideleg),
    .io_next_privilege_csr_mie(sv_ref w_specCore_io_next_privilege_csr_mie),
    .io_next_privilege_csr_mtvec(sv_ref w_specCore_io_next_privilege_csr_mtvec),
    .io_next_privilege_csr_mcounteren(sv_ref w_specCore_io_next_privilege_csr_mcounteren),
    .io_next_privilege_csr_mscratch(sv_ref w_specCore_io_next_privilege_csr_mscratch),
    .io_next_privilege_csr_mepc(sv_ref w_specCore_io_next_privilege_csr_mepc),
    .io_next_privilege_csr_mcause(sv_ref w_specCore_io_next_privilege_csr_mcause),
    .io_next_privilege_csr_mip(sv_ref w_specCore_io_next_privilege_csr_mip),
    .io_next_privilege_csr_mtval(sv_ref w_specCore_io_next_privilege_csr_mtval),
    .io_next_privilege_csr_pmpcfg_0(sv_ref w_specCore_io_next_privilege_csr_pmpcfg_0),
    .io_next_privilege_csr_pmpcfg_1(sv_ref w_specCore_io_next_privilege_csr_pmpcfg_1),
    .io_next_privilege_csr_pmpcfg_2(sv_ref w_specCore_io_next_privilege_csr_pmpcfg_2),
    .io_next_privilege_csr_pmpcfg_3(sv_ref w_specCore_io_next_privilege_csr_pmpcfg_3),
    .io_next_privilege_csr_pmpaddr_0(sv_ref w_specCore_io_next_privilege_csr_pmpaddr_0),
    .io_next_privilege_csr_pmpaddr_1(sv_ref w_specCore_io_next_privilege_csr_pmpaddr_1),
    .io_next_privilege_csr_pmpaddr_2(sv_ref w_specCore_io_next_privilege_csr_pmpaddr_2),
    .io_next_privilege_csr_pmpaddr_3(sv_ref w_specCore_io_next_privilege_csr_pmpaddr_3),
    .io_next_privilege_csr_stvec(sv_ref w_specCore_io_next_privilege_csr_stvec),
    .io_next_privilege_csr_scounteren(sv_ref w_specCore_io_next_privilege_csr_scounteren),
    .io_next_privilege_csr_sscratch(sv_ref w_specCore_io_next_privilege_csr_sscratch),
    .io_next_privilege_csr_sepc(sv_ref w_specCore_io_next_privilege_csr_sepc),
    .io_next_privilege_csr_scause(sv_ref w_specCore_io_next_privilege_csr_scause),
    .io_next_privilege_csr_stval(sv_ref w_specCore_io_next_privilege_csr_stval),
    .io_next_privilege_csr_satp(sv_ref w_specCore_io_next_privilege_csr_satp),
    .io_commit_exception(sv_ref w_specCore_io_commit_exception),
    .io_commit_readRs1(sv_ref w_specCore_io_commit_readRs1),
    .io_commit_rs1Addr(sv_ref w_specCore_io_commit_rs1Addr),
    .io_commit_readRs2(sv_ref w_specCore_io_commit_readRs2),
    .io_commit_rs2Addr(sv_ref w_specCore_io_commit_rs2Addr),
    .io_commit_rdAddr(sv_ref w_specCore_io_commit_rdAddr),
    .io_commit_rdData(sv_ref w_specCore_io_commit_rdData),
    .div__T_661_zero_unknown(sv_ref w___fv_specCore_div__T_661_zero_unknown),
    .div__T_679_zero_unknown(sv_ref w___fv_specCore_div__T_679_zero_unknown),
    .rem__T_694_zero_unknown(sv_ref w___fv_specCore_rem__T_694_zero_unknown),
    .rem__T_710_zero_unknown(sv_ref w___fv_specCore_rem__T_710_zero_unknown));
].
Fixpoint join_items (a b : @VModuleItems nat) : @VModuleItems nat := match a with VModuleItemsOne x => VModuleItemsCons x b | VModuleItemsCons x xs => VModuleItemsCons x (join_items xs b) end.
Definition generated_items := fold_right join_items items_15 [items_0; items_1; items_2; items_3; items_4; items_5; items_6; items_7; items_8; items_9; items_10; items_11; items_12; items_13; items_14].
Local Notation "'native_body'" := generated_items (in custom ce_module at level 99).
Definition generated_module : @VModuleDecl nat := #[
module CheckerWithAction (
  input logic sv_ref w_clock,
  input logic sv_ref w_reset,
  input logic sv_ref w_io_mem_read_valid,
  input logic [31:0] sv_ref w_io_mem_read_addr,
  input logic [5:0] sv_ref w_io_mem_read_memWidth,
  input logic [31:0] sv_ref w_io_mem_read_data,
  input logic sv_ref w_io_mem_write_valid,
  input logic [31:0] sv_ref w_io_mem_write_addr,
  input logic [5:0] sv_ref w_io_mem_write_memWidth,
  input logic [31:0] sv_ref w_io_mem_write_data,
  input logic [11:0] sv_ref w_io_irqLines,
  input logic [15:0] sv_ref w_io_fence_order,
  input logic sv_ref w_io_fence_instruction,
  input logic sv_ref w_io_fence_translation,
  input logic sv_ref w_io_fence_allVA,
  input logic sv_ref w_io_fence_allASID,
  input logic [19:0] sv_ref w_io_fence_vpn,
  input logic [8:0] sv_ref w_io_fence_asid,
  input logic sv_ref w_io_tlb_0_valid,
  input logic [31:0] sv_ref w_io_tlb_0_addr,
  input logic [31:0] sv_ref w_io_tlb_0_data,
  input logic sv_ref w_io_tlb_1_valid,
  input logic [31:0] sv_ref w_io_tlb_1_addr,
  input logic [31:0] sv_ref w_io_tlb_1_data,
  input logic sv_ref w_io_tlb_2_valid,
  input logic [31:0] sv_ref w_io_tlb_2_addr,
  input logic [31:0] sv_ref w_io_tlb_2_data,
  input logic sv_ref w_io_tlb_3_valid,
  input logic [31:0] sv_ref w_io_tlb_3_addr,
  input logic [31:0] sv_ref w_io_tlb_3_data,
  input logic sv_ref w_io_tlb_4_valid,
  input logic [31:0] sv_ref w_io_tlb_4_addr,
  input logic [31:0] sv_ref w_io_tlb_4_data,
  input logic sv_ref w_io_tlb_5_valid,
  input logic [31:0] sv_ref w_io_tlb_5_addr,
  input logic [31:0] sv_ref w_io_tlb_5_data,
  input logic sv_ref w_io_fetchPA_valid,
  input logic [31:0] sv_ref w_io_fetchPA_bits,
  input logic sv_ref w_io_instCommit_valid,
  input logic sv_ref w_io_instCommit_excp,
  input logic [31:0] sv_ref w_io_instCommit_inst,
  input logic [31:0] sv_ref w_io_instCommit_pc,
  input logic [31:0] sv_ref w_io_instCommit_npc,
  input logic [4:0] sv_ref w_io_writeback_rs1Addr,
  input logic [4:0] sv_ref w_io_writeback_rs2Addr,
  input logic [31:0] sv_ref w_io_writeback_rs1Data,
  input logic [31:0] sv_ref w_io_writeback_rs2Data,
  input logic sv_ref w_io_writeback_rdWen,
  input logic [4:0] sv_ref w_io_writeback_rdAddr,
  input logic [31:0] sv_ref w_io_writeback_rdData,
  input logic [1:0] sv_ref w_io_privilege_mode,
  input logic [31:0] sv_ref w_io_privilege_csr_mvendorid,
  input logic [31:0] sv_ref w_io_privilege_csr_marchid,
  input logic [31:0] sv_ref w_io_privilege_csr_mimpid,
  input logic [31:0] sv_ref w_io_privilege_csr_mhartid,
  input logic [31:0] sv_ref w_io_privilege_csr_mconfigptr,
  input logic [31:0] sv_ref w_io_privilege_csr_mstatus,
  input logic [31:0] sv_ref w_io_privilege_csr_misa,
  input logic [31:0] sv_ref w_io_privilege_csr_medeleg,
  input logic [31:0] sv_ref w_io_privilege_csr_mideleg,
  input logic [31:0] sv_ref w_io_privilege_csr_mie,
  input logic [31:0] sv_ref w_io_privilege_csr_mtvec,
  input logic [31:0] sv_ref w_io_privilege_csr_mcounteren,
  input logic [31:0] sv_ref w_io_privilege_csr_mstatush,
  input logic [31:0] sv_ref w_io_privilege_csr_medelegh,
  input logic [31:0] sv_ref w_io_privilege_csr_mscratch,
  input logic [31:0] sv_ref w_io_privilege_csr_mepc,
  input logic [31:0] sv_ref w_io_privilege_csr_mcause,
  input logic [31:0] sv_ref w_io_privilege_csr_mip,
  input logic [31:0] sv_ref w_io_privilege_csr_mtval,
  input logic [31:0] sv_ref w_io_privilege_csr_menvcfg,
  input logic [31:0] sv_ref w_io_privilege_csr_menvcfgh,
  input logic [31:0] sv_ref w_io_privilege_csr_mseccfg,
  input logic [31:0] sv_ref w_io_privilege_csr_mseccfgh,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpcfg_0,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpcfg_1,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpcfg_2,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpcfg_3,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpcfg_4,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpcfg_5,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpcfg_6,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpcfg_7,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpcfg_8,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpcfg_9,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpcfg_10,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpcfg_11,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpcfg_12,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpcfg_13,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpcfg_14,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpcfg_15,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_0,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_1,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_2,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_3,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_4,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_5,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_6,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_7,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_8,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_9,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_10,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_11,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_12,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_13,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_14,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_15,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_16,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_17,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_18,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_19,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_20,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_21,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_22,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_23,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_24,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_25,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_26,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_27,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_28,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_29,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_30,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_31,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_32,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_33,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_34,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_35,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_36,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_37,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_38,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_39,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_40,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_41,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_42,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_43,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_44,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_45,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_46,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_47,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_48,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_49,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_50,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_51,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_52,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_53,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_54,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_55,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_56,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_57,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_58,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_59,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_60,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_61,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_62,
  input logic [31:0] sv_ref w_io_privilege_csr_pmpaddr_63,
  input logic [31:0] sv_ref w_io_privilege_csr_mcycle,
  input logic [31:0] sv_ref w_io_privilege_csr_minstret,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_0,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_1,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_2,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_3,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_4,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_5,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_6,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_7,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_8,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_9,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_10,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_11,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_12,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_13,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_14,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_15,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_16,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_17,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_18,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_19,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_20,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_21,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_22,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_23,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_24,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_25,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_26,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_27,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounter_28,
  input logic [31:0] sv_ref w_io_privilege_csr_mcycleh,
  input logic [31:0] sv_ref w_io_privilege_csr_minstreth,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_0,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_1,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_2,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_3,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_4,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_5,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_6,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_7,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_8,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_9,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_10,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_11,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_12,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_13,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_14,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_15,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_16,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_17,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_18,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_19,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_20,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_21,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_22,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_23,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_24,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_25,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_26,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_27,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmcounterh_28,
  input logic [31:0] sv_ref w_io_privilege_csr_mcountinhibit,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_0,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_1,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_2,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_3,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_4,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_5,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_6,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_7,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_8,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_9,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_10,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_11,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_12,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_13,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_14,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_15,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_16,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_17,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_18,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_19,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_20,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_21,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_22,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_23,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_24,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_25,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_26,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_27,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmevent_28,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_0,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_1,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_2,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_3,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_4,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_5,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_6,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_7,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_8,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_9,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_10,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_11,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_12,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_13,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_14,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_15,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_16,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_17,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_18,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_19,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_20,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_21,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_22,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_23,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_24,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_25,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_26,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_27,
  input logic [31:0] sv_ref w_io_privilege_csr_mhpmeventh_28,
  input logic [31:0] sv_ref w_io_privilege_csr_stvec,
  input logic [31:0] sv_ref w_io_privilege_csr_scounteren,
  input logic [31:0] sv_ref w_io_privilege_csr_senvcfg,
  input logic [31:0] sv_ref w_io_privilege_csr_scountinhibit,
  input logic [31:0] sv_ref w_io_privilege_csr_sscratch,
  input logic [31:0] sv_ref w_io_privilege_csr_sepc,
  input logic [31:0] sv_ref w_io_privilege_csr_scause,
  input logic [31:0] sv_ref w_io_privilege_csr_stval,
  input logic [31:0] sv_ref w_io_privilege_csr_satp,
  input logic [31:0] sv_ref w_io_privilege_csr_stimecmp,
  input logic [31:0] sv_ref w_io_privilege_csr_stimecmph,
  input logic [1:0] sv_ref w_io_nextPrivilege_mode,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mvendorid,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_marchid,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mimpid,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhartid,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mconfigptr,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mstatus,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_misa,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_medeleg,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mideleg,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mie,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mtvec,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mcounteren,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mstatush,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_medelegh,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mscratch,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mepc,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mcause,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mip,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mtval,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_menvcfg,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_menvcfgh,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mseccfg,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mseccfgh,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpcfg_0,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpcfg_1,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpcfg_2,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpcfg_3,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpcfg_4,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpcfg_5,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpcfg_6,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpcfg_7,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpcfg_8,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpcfg_9,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpcfg_10,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpcfg_11,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpcfg_12,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpcfg_13,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpcfg_14,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpcfg_15,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_0,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_1,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_2,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_3,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_4,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_5,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_6,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_7,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_8,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_9,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_10,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_11,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_12,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_13,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_14,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_15,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_16,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_17,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_18,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_19,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_20,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_21,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_22,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_23,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_24,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_25,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_26,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_27,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_28,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_29,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_30,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_31,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_32,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_33,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_34,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_35,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_36,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_37,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_38,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_39,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_40,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_41,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_42,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_43,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_44,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_45,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_46,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_47,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_48,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_49,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_50,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_51,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_52,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_53,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_54,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_55,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_56,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_57,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_58,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_59,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_60,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_61,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_62,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_pmpaddr_63,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mcycle,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_minstret,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_0,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_1,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_2,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_3,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_4,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_5,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_6,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_7,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_8,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_9,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_10,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_11,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_12,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_13,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_14,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_15,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_16,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_17,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_18,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_19,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_20,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_21,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_22,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_23,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_24,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_25,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_26,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_27,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounter_28,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mcycleh,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_minstreth,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_0,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_1,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_2,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_3,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_4,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_5,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_6,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_7,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_8,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_9,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_10,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_11,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_12,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_13,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_14,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_15,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_16,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_17,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_18,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_19,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_20,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_21,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_22,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_23,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_24,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_25,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_26,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_27,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmcounterh_28,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mcountinhibit,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_0,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_1,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_2,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_3,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_4,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_5,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_6,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_7,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_8,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_9,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_10,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_11,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_12,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_13,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_14,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_15,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_16,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_17,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_18,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_19,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_20,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_21,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_22,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_23,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_24,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_25,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_26,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_27,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmevent_28,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_0,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_1,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_2,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_3,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_4,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_5,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_6,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_7,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_8,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_9,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_10,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_11,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_12,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_13,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_14,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_15,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_16,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_17,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_18,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_19,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_20,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_21,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_22,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_23,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_24,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_25,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_26,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_27,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_mhpmeventh_28,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_stvec,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_scounteren,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_senvcfg,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_scountinhibit,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_sscratch,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_sepc,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_scause,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_stval,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_satp,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_stimecmp,
  input logic [31:0] sv_ref w_io_nextPrivilege_csr_stimecmph,
  input logic sv_ref w_io_interrupt,
  output logic sv_ref w_io_fetch_0_valid,
  output logic [31:0] sv_ref w_io_fetch_0_addr,
  input logic [15:0] sv_ref w_io_fetch_0_data,
  input logic sv_ref w_io_fetch_0_fault,
  output logic sv_ref w_io_fetch_1_valid,
  output logic [31:0] sv_ref w_io_fetch_1_addr,
  input logic [15:0] sv_ref w_io_fetch_1_data,
  input logic sv_ref w_io_fetch_1_fault,
  input logic [32:0] sv_ref w___fv_specCore_div__T_661_zero_unknown,
  input logic [31:0] sv_ref w___fv_specCore_div__T_679_zero_unknown,
  input logic [31:0] sv_ref w___fv_specCore_rem__T_694_zero_unknown,
  input logic [31:0] sv_ref w___fv_specCore_rem__T_710_zero_unknown);
native_body
endmodule
].
