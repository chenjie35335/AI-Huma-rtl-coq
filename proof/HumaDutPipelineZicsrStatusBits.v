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
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut.
Import ModeDut.
From Huma Require Import HumaDutModeTrace.
From Huma Require Import HumaDutStatusBits HumaDutStatusData HumaDutStatusGate.
From Huma Require Import HumaDutArbMerge HumaDutWbBase.
From Huma Require Import HumaDutTrapNext HumaDutCsrNormalInject.
From Huma Require Import HumaCsrChecker HumaDutIrqEnabled.
From Huma Require Import HumaDutTrapNextWrite.
From Huma Require Import HumaDutTrapNextReplay.
From Huma Require Import HumaDutStatusShadow HumaDutPipelineStatusDelta HumaDutPipelineStatusData HumaDutPipelineStatusWarl HumaDutPipelineZicsrEnable HumaDutIrqCapture.
Module PipelineZicsrStatusBits.
Import TrapNext TrapNextWrite StatusBits StatusData StatusGate TrapNextReplay PipelineStatusWarl.
Lemma event old:Z.testbit (trap_word old) 6=Z.testbit (word old 235490) 6.
Proof.
 assert (M:forall x m a b,Z.testbit (machine x m a b) 6=Z.testbit x 6) by (intros;unfold machine;status_bit).
 assert (S0:forall x m a b,Z.testbit (supervisor x m a b) 6=Z.testbit x 6) by (intros;unfold supervisor;status_bit).
 unfold trap_word,dut. destruct (save_m old);[apply M|]. destruct (save_s old);[apply S0|].
 destruct (ret_m old);[apply M|]. destruct (ret_s old);[apply S0|reflexivity].
Qed.
Lemma six start env s j:DutTrace.legal start env s (S j) ->
 Z.testbit (word (fst(s(S j))) 235490) 6=false.
Proof.
 induction j as [|j IH];intro L;pose proof (DutEdge.previous _ _ _ _ L) as P;
 rewrite (StatusShadow.capture _ _ _ _ L).
 - rewrite (first_reset _ _ _ P). reflexivity.
 - specialize (IH P). destruct (flag (fst(s(S j))) 2);[|reflexivity].
   destruct (flag (fst(s(S j))) 57375);[|now rewrite event].
   unfold merge,HumaCsrChecker.band. rewrite Z.lor_spec,!Z.land_spec,!Z.mod_pow2_bits_low,IH by lia.
   destruct (CsrReadonly.write (fst(s(S j))) 0x300);destruct (Z.testbit (word (fst(s(S j))) 323818) 6);reflexivity.
Qed.
Definition side (m:bool):=if m then 0x1e051 else 0x18011.
Lemma split_bits m a b:
 (Z.land a (PipelineStatusDelta.mask m)=Z.land b (PipelineStatusDelta.mask m) <->
  Z.land a (side m)=Z.land b (side m) /\ Z.testbit a 11=Z.testbit b 11 /\ Z.testbit a 31=Z.testbit b 31).
Proof.
 split.
 - intro H. split.
   + apply (f_equal (fun z=>Z.land z (side m))) in H. cbn beta in H. rewrite <- !Z.land_assoc in H.
     destruct m;exact H.
   + split;[apply (f_equal (fun z=>Z.testbit z 11)) in H|apply (f_equal (fun z=>Z.testbit z 31)) in H];
       cbn beta in H;rewrite !Z.land_spec in H;
       match type of H with context [Z.testbit (PipelineStatusDelta.mask m) ?n] =>
       assert (T:Z.testbit (PipelineStatusDelta.mask m) n=true) by (destruct m;reflexivity);
       now rewrite T,!andb_true_r in H end.
 - intros [H [X Y]]. replace (PipelineStatusDelta.mask m) with (Z.lor (side m) (Z.lor (2^11) (2^31))) by (destruct m;reflexivity).
   rewrite !Z.land_lor_distr_r,H. f_equal. apply Z.bits_inj'. intros n I0.
   rewrite !Z.lor_spec,!Z.land_spec,!Z.pow2_bits_eqb by lia.
   destruct (Z.eq_dec n 11) as [->|N];[rewrite X;reflexivity|].
   destruct (Z.eq_dec n 31) as [->|B];[rewrite Y;reflexivity|].
   
   replace (11=?n) with false by (symmetry;apply Z.eqb_neq;lia).
   replace (31=?n) with false by (symmetry;apply Z.eqb_neq;lia).
   now rewrite !andb_false_r.
Qed.
Lemma projection k z:Z.land 0x7ffff7ff k=k ->
 Z.land (fixup z) k=Z.land z k.
Proof.
 intro H. rewrite <-H,Z.land_assoc,PipelineStatusDelta.preserved,<-Z.land_assoc,H. reflexivity.
Qed.
Definition balance m x y:= if m:bool then Z.land y 0x1e051=0
 else Z.land y 0x18011=Z.land x 0x18011.
Lemma side_exact m x y:Z.testbit x 6=false -> (m=true -> StatusShadow.hidden x=0) ->
 (Z.land (PipelineStatusDelta.dut m x y) (side m)=Z.land (PipelineStatusDelta.reference m x y) (side m) <->
 balance m x y).
Proof.
 intros B R. unfold PipelineStatusDelta.dut,PipelineStatusDelta.reference,PipelineStatusData.put,TrapNextWrite.merge.
 rewrite projection by (destruct m;reflexivity).
 rewrite !PipelineZicsrEnable.masked by (destruct m;vm_compute;split;discriminate || reflexivity).
 unfold PipelineStatusData.merge. destruct m.
 - specialize (R eq_refl). unfold StatusShadow.hidden in R. rewrite R,Z.lor_0_l,Z.land_lor_distr_l,<- !Z.land_assoc.
   change (Z.lor (Z.land x 0x40) (Z.land y 0x1e011)=Z.land y 0x40 <-> Z.land y 0x1e051=0).
   assert (X:Z.land x 0x40=0).
   { change 0x40 with (2^6). apply Z.bits_inj'. intros i I. rewrite Z.land_spec,Z.pow2_bits_eqb,Z.bits_0 by lia.
     destruct (Z.eqb_spec 6 i) as [<-|D];[rewrite B;reflexivity|apply andb_false_r]. }
   rewrite X,Z.lor_0_l. split.
   + intro E. apply (f_equal (fun z=>Z.land z 0x40)) in E as F. cbn beta in F.
     rewrite <- !Z.land_assoc in F. change (Z.land y 0=Z.land y 0x40) in F.
     rewrite Z.land_0_r in F. change 0x1e051 with (Z.lor 0x1e011 0x40).
     now rewrite Z.land_lor_distr_r,E,<-F.
   + intro E.
     change (Z.land y (Z.land 0x1e051 0x1e011)=Z.land y (Z.land 0x1e051 0x40)).
     now rewrite !Z.land_assoc,E,!Z.land_0_l.
 - rewrite !Z.land_lor_distr_l,<- !Z.land_assoc.
   change (Z.lor (Z.land x 0) (Z.land y 0x18011)=Z.lor (Z.land x 0x18011) (Z.land y 0) <-> balance false x y).
   rewrite !Z.land_0_r,Z.lor_0_l,Z.lor_0_r. reflexivity.
Qed.
Lemma field2 x y o:0<=o -> Z.testbit x o=Z.testbit y o ->
 Z.testbit x (1+o)=Z.testbit y (1+o) -> field x o 2=field y o 2.
Proof.
 intros O A B. apply Z.bits_inj'. intros n N. destruct (Z_lt_ge_dec n 2).
 - rewrite !field_bit by lia. assert (n=0 \/ n=1) as [->| ->] by lia;assumption.
 - unfold field. rewrite !bitSlice_alt by lia. unfold bitSlice'. rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Lemma mpp_field m x y:
 field (PipelineStatusData.merge m x y) 11 2=field (if m then y else x) 11 2.
Proof.
 destruct m;apply field2;[lia| | |lia| | ];unfold PipelineStatusData.merge;
  rewrite Z.lor_spec,!Z.land_spec;change (1+11) with 12;
  first [destruct (Z.testbit x 11),(Z.testbit y 11);reflexivity|destruct (Z.testbit x 12),(Z.testbit y 12);reflexivity].
Qed.
Lemma fs_field m x y:
 field (PipelineStatusData.merge m x y) 13 2=field (if m then x else y) 13 2.
Proof.
 destruct m;apply field2;[lia| | |lia| | ];unfold PipelineStatusData.merge;
  rewrite Z.lor_spec,!Z.land_spec;change (1+13) with 14;
  first [destruct (Z.testbit x 13),(Z.testbit y 13);reflexivity|destruct (Z.testbit x 14),(Z.testbit y 14);reflexivity].
Qed.
Lemma mpp_ok m x y:
 (Z.testbit (PipelineStatusDelta.dut m x y) 11=Z.testbit (PipelineStatusDelta.reference m x y) 11 <->
 field (if m then y else x) 11 2<>2).
Proof.
 unfold PipelineStatusDelta.dut,PipelineStatusDelta.reference,PipelineStatusData.put,fixup,TrapNextWrite.merge.
 rewrite !PipelineZicsrEnable.masked by (destruct m;vm_compute;split;discriminate || reflexivity).
 rewrite Z.lor_spec,!Z.land_spec,mpp_field.
 rewrite !part_bit by lia. cbn beta iota.
 assert (D:Z.testbit x 11 && Z.testbit (HumaCsrChecker.inv32 (mask_val m)) 11 ||
  Z.testbit y 11 && Z.testbit (mask_val m) 11=Z.testbit (if m then y else x) 11).
 { destruct m,(Z.testbit x 11),(Z.testbit y 11);reflexivity. }
 rewrite D. set (z:=if m then y else x). assert (U:Z.testbit (field z 11 2) 0=Z.testbit z 11) by (rewrite field_bit by lia;reflexivity). rewrite <-U.
 pose proof (bitSlice_bounds 11 13 z) as B. change (0<=field z 11 2<4) in B.
 assert (field z 11 2=0 \/ field z 11 2=1 \/ field z 11 2=2 \/ field z 11 2=3)
 as [->|[->|[->| ->]]] by lia;vm_compute;intuition discriminate.
Qed.
Lemma sd_ok m x y:
 (Z.testbit (PipelineStatusDelta.dut m x y) 31=Z.testbit (PipelineStatusDelta.reference m x y) 31 <->
 Z.testbit y 31=(field (if m then x else y) 13 2=?3)).
Proof.
 unfold PipelineStatusDelta.dut,PipelineStatusDelta.reference,PipelineStatusData.put,fixup,sd,TrapNextWrite.merge.
 rewrite !PipelineZicsrEnable.masked by (destruct m;vm_compute;split;discriminate || reflexivity).
 rewrite Z.lor_spec,!Z.land_spec,fs_field.
 rewrite part_bit by lia. change (31<?13) with false. cbn beta iota.
 rewrite part_bit by lia. change (31-13<?18) with false. cbn beta iota.
 destruct (field (if m then x else y) 13 2=?3),m,(Z.testbit x 31),(Z.testbit y 31);reflexivity.
Qed.
Definition checks m x y:=balance m x y /\ field (if m then y else x) 11 2<>2 /\
 Z.testbit y 31=(field (if m then x else y) 13 2=?3).
Lemma exact m x y:Z.testbit x 6=false -> (m=true -> StatusShadow.hidden x=0) ->
 (PipelineStatusDelta.agrees m x y <-> checks m x y).
Proof.
 intros B V. unfold PipelineStatusDelta.agrees,checks.
 rewrite split_bits,(side_exact _ _ _ B V),mpp_ok,sd_ok. reflexivity.
Qed.
End PipelineZicsrStatusBits.
