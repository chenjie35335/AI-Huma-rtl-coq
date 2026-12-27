From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutUValue.
From Huma Require Import HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutResult HumaDutResultPath HumaDutRdLookup HumaDutRdDecode
  HumaDutNoWrite HumaDutRdPlan HumaDutUpper HumaDutExMulWinner.
Module ExAlu.
Inductive kind := ADD | SUB | AND | OR | XOR.
Definition code c := match c with ADD | SUB => 0 | AND => 7 | OR => 6 | XOR => 4 end.
Definition funct7 c := match c with SUB => 32 | _ => 0 end.
Definition bin c := match c with
  | ADD => VBinAdd | SUB => VBinSub | AND => VBinBAnd | OR => VBinBOr | XOR => VBinBXor end.
Definition arithmetic c := match c with ADD | SUB => true | _ => false end.
Definition operation c := match c with
  | ADD => Z.add | SUB => Z.sub | AND => Z.land | OR => Z.lor | XOR => Z.lxor end.
Definition result c x y := (operation c x y) mod 2^32.
Definition encoding x c :=
  x mod 128 = 51 /\ bitSlice x 12 15 = code c /\ bitSlice x 25 32 = funct7 c.
Definition pin c := match c with
  | ADD => L 33484 826 345 | SUB => L 34807 826 346 | AND => L 52433 826 352
  | OR => L 51336 826 351 | XOR => L 44104 826 348 end.
Definition left := L 215200 826 228.
Definition right := L 215215 826 229.
Definition selected c := Result.Normal (Tap (id (pin c)) 32 None (page (pin c)) (idx (pin c))).
Definition binary c k a b := drives k 32 (VExprBinOp (bin c) (op a) (op b)).
Lemma checked c : binary c (pin c) left right /\ atwidth (pin c) 32.
Proof. destruct c;vm_compute;repeat constructor. Qed.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Local Notation G := (Select.good d st 32).
Lemma evaluate c k a b x y :
  binary c k a b -> G (op a) x -> G (op b) y -> G (op k) (result c x y).
Proof.
  intros T [X A] [Y B]. split;[apply Z.mod_pos_bound;lia|].
  apply (Frame.compute _ _ H _ _ _ _ _ _ T).
  unfold ev,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite A,B.
  assert (Q:forall z, Z.land ((z mod 2^32) mod 2^32) (Z.ones 32) = z mod 2^32)
    by (intro z;rewrite Z.land_ones,!Z.mod_mod by lia;reflexivity).
  destruct c.
  - change (value 32 (Z.land (((x mod 2^32+y mod 2^32) mod 2^32) mod 2^32) (Z.ones 32)) = value 32 (result ADD x y)).
    rewrite Q,(Z.mod_small _ _ X),(Z.mod_small _ _ Y). reflexivity.
  - change (value 32 (Z.land (((x mod 2^32-y mod 2^32) mod 2^32) mod 2^32) (Z.ones 32)) = value 32 (result SUB x y)).
    rewrite Q,(Z.mod_small _ _ X),(Z.mod_small _ _ Y). reflexivity.
  - change (value 32 (Z.land ((Z.land ((x mod 2^32) mod 2^32) ((y mod 2^32) mod 2^32) mod 2^32) mod 2^32) (Z.ones 32)) = value 32 (result AND x y)).
    rewrite Q,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity.
  - change (value 32 (Z.land ((Z.lor ((x mod 2^32) mod 2^32) ((y mod 2^32) mod 2^32) mod 2^32) mod 2^32) (Z.ones 32)) = value 32 (result OR x y)).
    rewrite Q,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity.
  - change (value 32 (Z.land ((Z.lxor ((x mod 2^32) mod 2^32) ((y mod 2^32) mod 2^32) mod 2^32) mod 2^32) (Z.ones 32)) = value 32 (result XOR x y)).
    rewrite Q,!Z.mod_mod,(Z.mod_small _ _ X),(Z.mod_small _ _ Y) by lia. reflexivity.
Qed.
Lemma reference c :
  word st (id (pin c)) = result c (word st 215200) (word st 215215).
Proof.
  destruct (checked c) as [T A].
  exact (ExMulWinner.read_word _ _ H _ _ _ A (evaluate c _ _ _ _ _ T
    (PhysicalPc.get _ _ H 215200 32 826 228 ltac:(vm_compute;auto))
    (PhysicalPc.get _ _ H 215215 32 826 229 ltac:(vm_compute;auto)))).
Qed.
End Circuit.
Definition pattern c := parts (funct7 c)
  (parts (parts 0 (code c) 10 3) (parts 0 51 5 7) 13 12) 7 25.
Definition outside r := negb (NoWrite.lit (RdPlan.key r) mod 128 =? 51).
Definition match_r c r := NoWrite.lit (RdPlan.key r) =? pattern c mod 2^32.
Fixpoint find c xs :=
  match xs with
  | [] => False
  | r::tl => if outside r then find c tl else
    NoWrite.kind (RdPlan.key r) = NoWrite.Rtype /\
    (if match_r c r then RdPlan.extra r = [] /\ RdPlan.payload r = selected c else find c tl)
  end.
Lemma found c : find c RdPlan.rows.
Proof. destruct c;vm_compute;repeat constructor. Qed.
Lemma lookup_rows st x c xs : encoding x c -> find c xs ->
  RdLookup.lookup st x xs = Some (selected c).
Proof.
  intros [O [F H]].
  assert (R:bitSlice x 0 7 = 51).
  { rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r. exact O. }
  assert (D:RdDecode.pattern x NoWrite.Rtype = pattern c).
  { cbn [RdDecode.pattern]. rewrite F,R,H. reflexivity. }
  induction xs as [|r tl IH];[contradiction|]. cbn [find RdLookup.lookup].
  destruct (outside r) eqn:P.
  - intro T. destruct (RdDecode.matches_word x (RdPlan.key r)) eqn:M;[|exact (IH T)].
    unfold outside in P. rewrite (Upper.opcode _ _ M),O in P. discriminate.
  - intros [K T]. unfold RdDecode.matches_word. rewrite K,D. unfold match_r in T.
    destruct (NoWrite.lit _ =? _);[destruct T as [-> ->];reflexivity|exact (IH T)].
Qed.
Theorem write d st x c pc : observed d st -> encoding x c ->
  UValue.write st x pc = Some (result c (word st 215200) (word st 215215)).
Proof.
  intros H K. unfold UValue.write,RdLookup.source. rewrite (proj1 K),(lookup_rows st _ _ _ K (found c)).
  change (Some (word st (id (pin c))) = Some (result c (word st 215200) (word st 215215))).
  now rewrite (reference d st H).
Qed.
End ExAlu.
