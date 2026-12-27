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
Module StatusShadow.
Import TrapNext TrapNextWrite StatusBits StatusData StatusGate TrapNextReplay.
Local Open Scope Z_scope.
Definition hidden x := Z.land x 0xff81e615.
Definition written x := Z.land x 0x8001e011.
Lemma identical x y : (forall i:nat,(i<32)%nat -> Z.testbit 0xff81e615 (Z.of_nat i)=true ->
  Z.testbit x (Z.of_nat i)=Z.testbit y (Z.of_nat i)) -> hidden x=hidden y.
Proof.
 intro R. unfold hidden. apply Z.bits_inj'. intros i I. rewrite !Z.land_spec.
 destruct (Z_lt_ge_dec i 32) as [B|B].
 - rewrite <- (Z2Nat.id i I). destruct (Z.testbit 0xff81e615 (Z.of_nat (Z.to_nat i))) eqn:E;
   [now rewrite (R (Z.to_nat i) ltac:(lia) E)|now rewrite !andb_false_r].
 - assert (E:Z.testbit 0xff81e615 i=false).
   { change 0xff81e615 with (0xff81e615 mod 2^32). apply Z.mod_pow2_bits_high;lia. }
   now rewrite E,!andb_false_r.
Qed.
Lemma automatic old : hidden (trap_word old)=hidden (word old 235490).
Proof.
 assert (M:forall x m a b,hidden (machine x m a b)=hidden x).
 { intros. apply identical. intro i. do 32 (destruct i;[intros;try discriminate;unfold machine;status_bit|]). lia. }
 assert (S0:forall x m a b,hidden (supervisor x m a b)=hidden x).
 { intros. apply identical. intro i. do 32 (destruct i;[intros;try discriminate;unfold supervisor;status_bit|]). lia. }
 unfold trap_word,dut. destruct (save_m old);[apply M|]. destruct (save_s old);[apply S0|].
 destruct (ret_m old);[apply M|]. destruct (ret_s old);[apply S0|reflexivity].
Qed.
Lemma write_mask m x y : hidden x=written x ->
 hidden (merge m x y)=written y.
Proof.
 unfold hidden,written,merge,band. intro R.
 rewrite Z.land_lor_distr_l,!Z.mod_mod by lia.
 rewrite <- !Z.land_ones by lia. rewrite <- !Z.land_assoc.
 assert (X:Z.land x 0x7f800604=0).
 { apply (f_equal (fun z=>Z.land z 0x7f800604)) in R. cbn beta in R.
   rewrite <- !Z.land_assoc in R. change (Z.land x 0x7f800604=Z.land x 0) in R.
   now rewrite Z.land_0_r in R. }
 destruct m;change (Z.lor (Z.land x 0x7f800604) (Z.land y 0x8001e011)=Z.land y 0x8001e011);
 now rewrite X,Z.lor_0_l.
Qed.
Definition update old x := if flag old 57375 then word old 323818 else x.
Section Gates.
Variables d old:State.
Hypothesis H:observed d old.
Local Notation G := (good d old 32).
Lemma command : flag old 57375=true ->
 word old 57382=merge (CsrReadonly.write old 0x300) (word old 235490) (word old 323818).
Proof.
  intro E.
  pose proof (CsrNormalInject.gate d old H 57281 239 57280 942 0x300
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as A.
  pose proof (CsrNormalInject.gate d old H 57304 250 57303 953 0x100
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia)) as C.
  pose proof (ReadRoute.bit_value _ _ _ _ (gate_or d old H 57375 309 62 57281 57304 _ _
    ltac:(vm_compute;reflexivity) A C)) as F.
  rewrite E in F.
  assert (R : CsrReadonly.write old 0x100 = negb (CsrReadonly.write old 0x300)).
  { destruct (CsrReadonly.write old 0x300) eqn:T;[|symmetry;exact F].
    unfold CsrReadonly.write in *. apply andb_true_iff in T as [_ T]. apply Z.eqb_eq in T.
    rewrite T;apply andb_false_r. }
  rewrite R in C. exact (merged d old H _ A C).
Qed.
Lemma mux : word old 323629=if flag old 57375 then word old 57382 else trap_word old.
Proof.
  destruct (trap_value _ _ H) as [T X].
  pose proof (PhysicalPc.get d old H 235490 32 848 849 ltac:(vm_compute;auto)) as Q.
  pose proof (tap_bit d old H 57375 309 62 ltac:(vm_compute;auto)) as C.
  pose proof (gate_or d old H 57383 357 305 57123 57375 _ _ ltac:(vm_compute;reflexivity) T C) as A.
  pose proof (LoadLogic.mux d old H 323634 358 135 32 57123 (node 57131) (node 235490)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) T X Q) as M.
  pose proof (LoadLogic.mux d old H 323633 359 94 32 57375 (node 57382) (node 323634)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) C
    (PhysicalPc.get _ _ H 57382 32 325 175 ltac:(vm_compute;auto)) M) as N.
  pose proof (LoadLogic.mux d old H 323629 360 94 32 57383 (node 323633) (node 235490)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) A N Q) as R.
  rewrite (CsrWrite.same _ _ _ _ R).
  destruct (flag old 57375) eqn:F.
  - now rewrite orb_true_r.
  - destruct (falls old) eqn:L;[reflexivity|now rewrite (automatic_hold _ L)].
Qed.
Lemma reset_mux b z : PhysicalGuard.read d old 2 b -> G (node 379610) z ->
  word old 323632 = if b then word old 323629 else 0.
Proof.
  intros R Z.
  pose proof (PhysicalPc.get d old H 323629 32 360 94 ltac:(vm_compute;auto)) as X.
  pose proof (LoadLogic.mux d old H 323630 360 461 32 2 (node 323629) (node 379610)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) R X Z) as M.
  assert (O:G (RV.lit 32 0) 0) by (split;[lia|reflexivity]).
  pose proof (LoadLogic.mux d old H 323632 365 127 32 2 (node 323630) (RV.lit 32 0)
    _ _ _ ltac:(vm_compute;reflexivity) ltac:(lia) R M O) as N.
  rewrite (CsrWrite.same _ _ _ _ N). now destruct b.
Qed.
End Gates.
Fixpoint data (s:nat->IFF) j :=
 match j with
 | O=>0
 | S t=>let old:=fst(s t) in if flag old 2 then update old (data s t) else 0
 end.
Lemma capture start env snapshots j :
 DutTrace.legal start env snapshots (S j) ->
 let old := fst (snapshots j) in let st := fst (snapshots (S j)) in
 word st 235490 = if flag old 2 then (if flag old 57375 then
   merge (CsrReadonly.write old 0x300) (word old 235490) (word old 323818)
   else trap_word old) else 0.
Proof.
  intros L old st.
  destruct (DutEdge.at_edge _ _ _ _ L) as [p [P U]].
  destruct (DutInput.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d [H [I D]]].
  assert (T : row_at inputs 7 1264 = Some (RV.Eqn 379610 32 false None (RV.resize 32 (RV.lit 1 0))))
    by (vm_compute;reflexivity).
  destruct (D _ _ _ T) as [v [Y V]].
  assert (X : good d old 32 (node 379610) v) by exact (conj Y (eq_trans (I _ _ _ T) V)).
  destruct (D _ _ _ Retire.reset_row) as [z [B Z]].
  change (0<=z<2) in B. change (sfind 2 (env j) = value 1 z) in Z.
  assert (R : rd d old 2 = value 1 z) by exact (eq_trans (I _ _ _ Retire.reset_row) Z).
  assert (E : exists b, z=Z.b2z b).
  { assert (z=0 \/ z=1) as [->| ->] by lia;[exists false|exists true];reflexivity. }
  destruct E as [b ->].
  pose proof (EdgeRetire.capture p old st 235490 32 323632 848 849 365 127 P U
      ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)) as C.
  assert (J:word st 235490 = word old 323632) by (unfold word;now rewrite C).
 rewrite J,(ReadRoute.bit_value d old 2 b R),(reset_mux d old H b v R X).
 destruct b;[|reflexivity]. rewrite (mux d old H).
 destruct (flag old 57375) eqn:W;[exact (command _ _ H W)|reflexivity].
Qed.
Theorem replay start env s j : DutTrace.legal start env s (S j) ->
 hidden (word (fst (s (S j))) 235490)=written (data s (S j)).
Proof.
 induction j as [|j IH];intro L;pose proof (DutEdge.previous _ _ _ _ L) as P.
 - rewrite (capture _ _ _ _ L). cbn [data]. rewrite (first_reset _ _ _ P). reflexivity.
 - specialize (IH P). rewrite (capture _ _ _ _ L). cbn [data] in *.
   destruct (flag (fst (s (S j))) 2);[|reflexivity].
   unfold update at 1. destruct (flag (fst (s (S j))) 57375);[|now rewrite automatic].
   apply write_mask. rewrite IH.
   apply (f_equal (fun z=>Z.land z 0x8001e011)) in IH.
   unfold hidden,written in *. cbn beta in IH. rewrite <- !Z.land_assoc in IH. exact (eq_sym IH).
Qed.
(* Only the last status write after the last reset can affect a read.
   Both MSTATUS and SSTATUS overwrite all seven mismatching bits. *)
Fixpoint latest (s:nat->IFF) j : option nat :=
 match j with
 | O=>None
 | S k=>let st:=fst(s k) in
    if flag st 2 then if flag st 57375 then Some k else latest s k else None
 end.
Lemma origin s j :
 data s j=match latest s j with None=>0 | Some k=>word (fst(s k)) 323818 end.
Proof.
 induction j as [|j IH];[reflexivity|].
 cbn [data latest]. unfold update. destruct (flag _ 2);[destruct (flag _ 57375)|];auto.
Qed.
Definition compatible s j := forall k,latest s j=Some k -> written (word (fst(s k)) 323818)=0.
Theorem exact_mask start env s j : DutTrace.legal start env s (S j) ->
 hidden (word (fst(s(S j))) 235490)=0 <-> compatible s (S j).
Proof.
 intro L. rewrite (replay _ _ _ _ L),origin. unfold compatible.
 destruct (latest s (S j)) as [k|].
 - split;[intros Z a E;inversion E;subst;exact Z|intro F;exact (F k eq_refl)].
 - split;[intros Z a E;discriminate|intros;reflexivity].
Qed.
End StatusShadow.
