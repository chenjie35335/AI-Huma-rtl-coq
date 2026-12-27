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
From Huma Require Import HumaDutCsrNormalReadHead HumaDutCsrNormalReadSelect
  HumaDutCsrNormalRead HumaDutCsrNormalSkip HumaDutCsrNormalData HumaStoreChecker
  HumaDutCsrNormalReadResult.
Import Bus.
Local Open Scope Z_scope.
From Huma Require Import HumaDutCsrPathHeld HumaDutCsrPathReadPort HumaDutCsrNormalReadView
 HumaDutCsrReadonly HumaDutCsrNormalBuffer HumaDutCsrNormalPort HumaDutCsrNormalRequest
 HumaDutRdLookup HumaDutRdPlan HumaDutRdDecode HumaDutUpper HumaDutNoWrite HumaDutUValue
 HumaDutGprAddr HumaDutResult HumaDutResultPath HumaDutCsrPathRequest HumaDutCsrNormalImmediate.
From Huma Require Import HumaDutCsrPathLookup HumaDutCsrPathPermit.
From Huma Require Import HumaDutCsrPathTrapHeld HumaDutCsrNormalPins.
Module CsrPathReadValue.
Import CsrNormalReadHead CsrNormalReadSelect CsrNormalReadResult CsrPathHeld.
Definition covers c := CsrNormalRead.shared c \/ c=BankPins.csr42 \/ c=BankPins.csr43.
Lemma shared f : covers (bank f).
Proof. destruct f as [| | | | | |[]];unfold covers,CsrNormalRead.shared;cbn [bank CsrPathTrapHeld.bank];tauto. Qed.
Lemma captured d old st f : observed d old -> DutEdge.updates d old st ->
 word st (pre (cs (bank f)))=word old (physical f).
Proof.
 intros H U. destruct f as [| | | | | |[]].
 - exact (CsrReadonly.sample d old H st 232777 32 235489 846 811 848 848 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)
    (PhysicalPc.get _ _ H 235489 32 848 848 ltac:(vm_compute;auto))).
 - exact (CsrReadonly.sample d old H st 232805 32 235477 846 839 848 836 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)
    (PhysicalPc.get _ _ H 235477 32 848 836 ltac:(vm_compute;auto))).
 - exact (CsrReadonly.sample d old H st 232803 32 235479 846 837 848 838 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)
    (PhysicalPc.get _ _ H 235479 32 848 838 ltac:(vm_compute;auto))).
 - exact (CsrReadonly.sample d old H st 232800 32 235481 846 834 848 840 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)
    (PhysicalPc.get _ _ H 235481 32 848 840 ltac:(vm_compute;auto))).
 - exact (CsrReadonly.sample d old H st 232769 32 235492 846 803 848 851 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)
    (PhysicalPc.get _ _ H 235492 32 848 851 ltac:(vm_compute;auto))).
 - exact (CsrReadonly.sample d old H st 232772 32 235491 846 806 848 850 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)
    (PhysicalPc.get _ _ H 235491 32 848 850 ltac:(vm_compute;auto))).
 - exact (CsrReadonly.sample d old H st 232770 32 235484 846 804 848 843 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)
    (PhysicalPc.get _ _ H 235484 32 848 843 ltac:(vm_compute;auto))).
 - exact (CsrReadonly.sample d old H st 232768 32 235485 846 802 848 844 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)
    (PhysicalPc.get _ _ H 235485 32 848 844 ltac:(vm_compute;auto))).
 - exact (CsrReadonly.sample d old H st 232779 32 235488 846 813 848 847 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)
    (PhysicalPc.get _ _ H 235488 32 848 847 ltac:(vm_compute;auto))).
 - exact (CsrReadonly.sample d old H st 232801 32 235478 846 835 848 837 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)
    (PhysicalPc.get _ _ H 235478 32 848 837 ltac:(vm_compute;auto))).
 - exact (CsrReadonly.sample d old H st 232802 32 235476 846 836 848 835 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)
    (PhysicalPc.get _ _ H 235476 32 848 835 ltac:(vm_compute;auto))).
 - exact (CsrReadonly.sample d old H st 232804 32 235480 846 838 848 839 _ U
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(lia)
    (PhysicalPc.get _ _ H 235480 32 848 839 ltac:(vm_compute;auto))).
Qed.
Lemma physical_value d st f : observed d st -> word st 53425=addr (bank f) ->
 word st 57202=word st (physical f).
Proof.
 intros H E. pose proof (CsrPathReadPort.bus _ _ H) as X. rewrite E in X.
 destruct f as [| | | | | |[]];cbn [physical bank CsrPathTrapHeld.bank CsrPathTrapHeld.physical addr BankPins.csr42 BankPins.csr43 CsrNormalPins.csr39 CsrNormalPins.csr40 CsrNormalPins.csr41 CsrNormalPins.csr45 CsrNormalPins.csr47 CsrNormalPins.csr48 BankPins.csr34 BankPins.csr46 BankPins.csr52 BankPins.csr53
      Z.eqb Pos.eqb] in X |- *;rewrite ?Z.lor_0_l,?Z.lor_0_r in X;exact X.
Qed.
Lemma decode d st : observed d st -> forall c, covers c -> word st 216475=addr c ->
 raw st=word st (pre (cs c)) /\ mask st=bits (addr c).
Proof.
 intros H c [S|[->| ->]] E.
 { exact (CsrNormalReadSelect.decode _ _ H _ S E). }
 all: unfold raw,mask;rewrite E;split;reflexivity.
Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma actual c : covers c -> rv32 st -> flag st 223308=true -> word st 216475=addr c ->
  CsrNormalData.prior st = view st (addr c) (word st (pre (cs c))).
Proof.
  intros S M F X.
  destruct (decode _ _ H c S X) as [A B].
  destruct (head _ _ H) as [D N]. rewrite A in D. rewrite B in N.
  pose proof (masked d st H _ _ D N) as Z0.
  pose proof (tap_bit _ _ H 223308 819 265 ltac:(vm_compute;auto)) as T. rewrite F in T.
  assert (G:good d st 64 (RV.lit 64 0) 0) by (split;[lia|reflexivity]).
  pose proof (mux d st H 72505 819 717 64 223308 (node 72492) (RV.lit 64 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) T Z0 G) as K.
  pose proof (tap_bit _ _ H 72518 42 269 ltac:(vm_compute;auto)) as P.
  pose proof (widen _ _ _ _ (crop _ _ H)) as W. rewrite (CsrWrite.same _ _ _ _ D) in W.
  pose proof (mux d st H 72523 819 868 64 72518 (wide cropped) (node 72505) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) P W K) as Q.
  pose proof (gate_or d st H 72537 500 219 219175 223203 _ _ ltac:(vm_compute;reflexivity)
    (CsrNormalSkip.select _ _ 219175 491 131 833 H ltac:(vm_compute;reflexivity) ltac:(lia))
    (CsrNormalSkip.select _ _ 223203 491 359 321 H ltac:(vm_compute;reflexivity) ltac:(lia))) as U.
  rewrite X in U. change (PhysicalGuard.read d st 72537 (epc (addr c))) in U.
  pose proof (mux d st H 72546 820 44 64 72537 (node 72523) (node 72505) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) U Q K) as J.
  pose proof (tap_bit _ _ H 72559 94 941 ltac:(vm_compute;auto)) as R.
  rewrite (word_length _ _ H M) in R.
  destruct (mux d st H 72564 820 195 64 72559 (node 72546) (RV.lit 64 0) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) R J G) as [_ Y].
  assert (V:rd d st 72564 = value 64 (view st (addr c) (word st (pre (cs c))))).
  { unfold view. destruct (epc (addr c)),(flag st 72518);exact Y. }
  rewrite (proj1 (typed _ _ H 820 195 72564 64 ltac:(vm_compute;auto))) in V.
  unfold CsrNormalData.prior. unfold word at 1. rewrite V.
  change (bitSlice (view st (addr c) (word st (pre (cs c)))) 0 32 = view st (addr c) (word st (pre (cs c)))).
  rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.pow_0_r,Z.div_1_r. apply Z.mod_small.
  pose proof (proj1 D) as L. unfold view. destruct (epc (addr c) && flag st 72518).
  - unfold clear. pose proof (Z.div_mod (word st (pre (cs c))) 4 ltac:(lia)).
    pose proof (Z.mod_pos_bound (word st (pre (cs c))) 4 ltac:(lia)).
    change (0<=word st (pre (cs c))/4*4<4294967296). lia.
  - apply (HumaStoreChecker.bitwise_bounded Z.land andb _ _ _ Z.land_spec eq_refl);try lia.
    unfold bits. destruct (addr c =? 833),(addr c =? 321);lia.
Qed.
End Circuit.
(* The two EPC reads use the unmasked storage on DUT, while the reference
   suppresses the low instruction-alignment bits. All other rows use n=0. *)
Definition low st a :=
 if epc a && flag st 72518 then 2 else if a=?833 then 2 else if a=?321 then 1 else 0.
Definition visible st a q := q mod 2^(low st a)=0.
Lemma preserved st a q : 0<=q<2^32 -> visible st a q -> view st a q=q.
Proof.
 unfold visible,view,low. intros B V.
 destruct (epc a && flag st 72518).
 - change (q mod 4=0) in V. unfold clear. pose proof (Z.div_mod q 4 ltac:(lia)). lia.
 - set (n:=if a=?833 then 2 else if a=?321 then 1 else 0) in *.
   assert (W:Z.lor (bits a) (Z.ones n)=Z.ones 32 /\ 0<=n).
   { unfold n,bits. destruct (a=?833),(a=?321);split;[reflexivity|lia|reflexivity|lia|reflexivity|lia|reflexivity|lia]. }
   destruct W as [E N]. pose proof (f_equal (Z.land q) E) as L.
   now rewrite Z.land_lor_distr_r,!Z.land_ones,V,Z.lor_0_r,(Z.mod_small _ _ B) in L by lia.
Qed.
Lemma common d st f : observed d st -> rv32 st -> word st 216475=addr (bank f) ->
 visible st (addr (bank f)) (word st (pre (cs (bank f)))) ->
 bitSlice (word st 74574) 0 32=word st (pre (cs (bank f))).
Proof.
 intros H M X Vis. pose proof (proj1 (CsrPathPermit.gates d st H)) as Gate. rewrite X in Gate.
 assert (Y0:CsrPathLookup.supported (addr (bank f))=true) by (destruct f as [| | | | | |[]];vm_compute;reflexivity).
 pose proof (actual _ _ H _ (shared f) M (eq_trans Gate Y0) X) as V.
 assert (Y:PhysicalGuard.read d st 74569 false).
 { pose proof (gate_or d st H 74569 500 212 74555 74560 _ _ ltac:(vm_compute;reflexivity)
    (BankRef.choose _ _ H 74555 491 97 836 ltac:(vm_compute;reflexivity) ltac:(lia))
    (BankRef.choose _ _ H 74560 491 98 324 ltac:(vm_compute;reflexivity) ltac:(lia))) as U.
   rewrite X in U. destruct f as [| | | | | |[]];exact U. }
 pose proof (widen _ _ _ _ (CsrNormalData.source d st H)) as W.
 destruct (mux d st H 74574 820 348 64 74569 (node 74542) (wide CsrNormalData.src) _ _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) Y
    (PhysicalPc.get _ _ H 74542 64 819 566 ltac:(vm_compute;auto)) W) as [_ S0].
 assert (Z:word st 74574=CsrNormalData.prior st).
 { change (rd d st 74574=value 64 (CsrNormalData.prior st)) in S0.
   rewrite (proj1 (typed _ _ H 820 348 74574 64 ltac:(vm_compute;auto))) in S0.
   unfold word. now rewrite S0. }
 rewrite Z. pose proof (proj1 (CsrNormalData.source d st H)) as B.
 rewrite bitSlice_alt by lia. unfold bitSlice'. replace (32-0) with 32 by lia. rewrite Z.pow_0_r,Z.div_1_r,(Z.mod_small _ _ B),V.
 assert (G:0<=word st (pre (cs (bank f)))<2^32).
 { destruct (decode _ _ H _ (shared f) X) as [D _].
   rewrite <-D. exact (proj1 (proj1 (head _ _ H))). }
 exact (preserved _ _ _ G Vis).
Qed.
Definition csr r:= negb (NoWrite.lit (RdPlan.key r) mod 128=?115) ||
 match RdPlan.payload r with
 | Result.Normal (Tap k w (Some o) _ _) => (k=?74574) && (w=?64) && (o=?0)
 | _ => false end.
Lemma verified : forallb csr RdPlan.rows=true.
Proof. vm_compute;reflexivity. Qed.
Lemma route st x xs : forallb csr xs=true -> x mod 128=115 ->
 forall d,RdLookup.lookup st x xs=Some d -> ResultPath.payload st d=bitSlice (word st 74574) 0 32.
Proof.
 induction xs as [|r rs IH];[intros;discriminate|].
 intros T O d. apply andb_true_iff in T as [T Q]. cbn [RdLookup.lookup].
 destruct (RdDecode.matches_word x (RdPlan.key r)) eqn:A;[|apply IH;assumption].
 unfold csr in T. rewrite (Upper.opcode _ _ A),O in T. cbn [Z.eqb Pos.eqb negb orb] in T.
 assert (V:ResultPath.payload st (RdPlan.payload r)=bitSlice (word st 74574) 0 32).
 { destruct (RdPlan.payload r) as [[k w [o|] p n]| | |];try discriminate.
   rewrite !andb_true_iff,!Z.eqb_eq in T. destruct T as [[-> ->] ->]. reflexivity. }
 specialize (IH Q O d). generalize (RdPlan.extra r).
 intro l. induction l as [|[n []] l IHl];cbn [RdPlan.gates];try (intro U;inversion U;exact V).
 all: destruct (flag st n);assumption.
Qed.
End CsrPathReadValue.

