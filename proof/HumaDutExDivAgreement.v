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
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
From Huma Require Import HumaDutExDiv HumaDiv HumaDutArbBus.
(* The actual MExtension multiplexers from CheckerWithAction.sv, lines
   5171-5174, 5277, 5380-5381, 5484, in the joined generated netlist. *)
From Stdlib Require Import FSets.FMapPositive.
From Huma Require Import HumaDutStqWrite HumaDutExDivStep.
From Huma Require Import HumaDutExDivZero.
From Huma Require Import HumaDutExDivShape.
From Huma Require Import HumaDutExDivSound HumaDutExDivRows HumaDutExDivTrace
 HumaDutExDivSign HumaDutExDivLoad HumaDutExDivTrans.
From Huma Require Import HumaDutExDivMode HumaDutExDivRoute HumaDutExDivBus
 HumaDutExDivRef HumaDutArbResults.
From Huma Require Import HumaDutExDivFinal HumaDutExDivRefArith HumaDutExDivRefSigned HumaDutStqWrite.
Module ExDivAgreement.
Import ExDiv ExDivSign ExDivTrans ExDivTrace ExDivRoute ExDivBus ExDivFinal ExDivRef.
Section Ref.
Variables d st:State.
Hypotheses (H:observed d st) (R:routed d st).
Lemma cmp k l p n v z :
 row_at cells p n=Some (assignment k 1 (VExprBinOp VBinEq (node l) (RV.lit 32 v))) ->
 PhysicalPc.holds d st l 32 z -> 0<=v<2^32 -> PhysicalGuard.read d st k (z=?v).
Proof.
 intros M [Z0 V] W. apply (compute _ _ H _ _ _ _ _ _ M).
 unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in V. rewrite V.
 change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((z mod 2^32)=?(v mod 2^32))))) =
     value 1 (Z.b2z (z=?v))).
 rewrite (Z.mod_small _ _ Z0),(Z.mod_small _ _ W). destruct (z=?v);reflexivity.
Qed.
Lemma signed_value : y st<>0 ->
 ref_pair st true = Divider.reference true (x st) (y st).
Proof.
 intro Nonzero.
 pose proof (cmp 59522 215200 826 310 Divider.high _ ltac:(vm_compute;reflexivity)
   (bx _ _ H) ltac:(unfold Divider.high;lia)) as X.
 pose proof (cmp 59527 215215 826 358 (Divider.radix-1) _ ltac:(vm_compute;reflexivity)
   (by0 _ _ H) ltac:(unfold Divider.radix;lia)) as Y.
 pose proof (gate_and _ _ H 59536 826 494 59522 59527 _ _ ltac:(vm_compute;reflexivity) X Y) as O.
 destruct ((x st=?Divider.high) && (y st=?Divider.radix-1)) eqn:E.
 - apply andb_true_iff in E as [A B]. apply Z.eqb_eq in A,B.
   rewrite (proj1 (div_overflow _ _ H A B)),A,B;reflexivity.
 - pose proof (select32 _ _ H 62819 826 625 59536 (RV.lit 32 0) (node 62806) false 0 _
    ltac:(vm_compute;reflexivity) O (conj (ltac:(lia):0<=0<2^32) eq_refl)
    (PhysicalPc.get _ _ H 62806 32 826 360 ltac:(vm_compute;auto))) as V.
   pose proof (select32 _ _ H 59549 826 624 59536 (RV.lit 32 2147483648)
     (tap_expr 32 (Tap 59495 33 (Some 0) 826 356)) false 2147483648 _
     ltac:(vm_compute;reflexivity) O (conj (ltac:(lia):0<=2147483648<2^32) eq_refl)
     (good_tap _ _ H 32 (Tap 59495 33 (Some 0) 826 356) ltac:(lia)
       ltac:(vm_compute;repeat constructor;discriminate))) as D.
   change (word st 59549 = StqWrite.cut (word st 59495) 0 32) in D.
   unfold Divider.reference. rewrite (pair_mux _ _ H), (proj2 (Z.eqb_neq _ _) Nonzero),D,V.
   rewrite (ExDivRefSigned.quotient _ _ H R Nonzero),
     (ExDivRefArith.signed_remainder _ _ H R Nonzero);reflexivity.
Qed.
Theorem all_cases sg :
 ref_pair st sg = Divider.reference sg (x st) (y st).
Proof.
 destruct (Z.eq_dec (y st) 0) as [Y|Y].
 - rewrite (proj1 (div_zero _ _ H sg Y)),Y;reflexivity.
 - destruct sg;[exact (signed_value Y)|].
   destruct (ExDivRefArith.unsigned_value _ _ H R Y) as [Q M].
   pose proof (proj1 (bx _ _ H)) as X. pose proof (proj1 (by0 _ _ H)) as B.
   unfold Divider.reference. rewrite (pair_mux _ _ H),(proj2 (Z.eqb_neq _ _) Y),Q,M.
   change ((x st mod y st mod 2^32,x st / y st mod 2^32) =
     (Z.rem (x st) (y st) mod 2^32, (x st ÷ y st) mod 2^32)).
   rewrite Z.quot_div_nonneg,Z.rem_mod_nonneg by lia;reflexivity.
Qed.
Lemma selected_answer u :
 ref_inputs st u -> DC.expected u=ref_selected st u.
Proof. intros [A B]. unfold ref_selected,DC.expected. rewrite A,B,all_cases;reflexivity. Qed.
End Ref.
Lemma sampled u init env snapshots j :
 DutTrace.legal init env snapshots j -> ref_inputs (st snapshots j) u ->
 DC.expected u=ref_selected (st snapshots j) u.
Proof.
 intro L. destruct (DutInput.at_edge _ _ _ _ L) as (d & H & Input & Def).
 apply (selected_answer _ _ H).
 intros k p n T. unfold input_at in T.
 destruct (row_at inputs p n) as [[h w b addr e]|] eqn:E;[|contradiction].
 destruct addr;[contradiction|]. change (h=k) in T. subst k.
 destruct (Def _ _ _ E) as [v [_ Y]]. eexists. exact (eq_trans (Input _ _ _ E) Y).
Qed.
(* s is a candidate reference cycle. The issue-to-retirement connection
   must still identify s, match operands, and select the instruction. *)
Theorem writeback b init env snapshots j :
 selected b -> DutTrace.legal init env snapshots (S j) -> (0<j)%nat ->
 let z:=unit_inst b in let frame:=st snapshots j in let w:=bus_port b in
 sel frame (done (ctl z))=true ->
 exists u older, log env snapshots z j = u::older /\
   word frame (id (winner (ctl z))) = 1 /\ selected_tag frame w=DC.destination u /\
   word frame (out_key b)=DC.expected u /\
   (permit frame w=true -> snd (DC.destination u)=true ->
     In (DC.expected u) (ArbResults.results frame (snd (fst (DC.destination u))))) /\
   (forall s, DutTrace.legal init env snapshots s -> ref_inputs (st snapshots s) u ->
      word frame (out_key b)=ref_selected (st snapshots s) u).
Proof.
 intros B L J z frame w Done.
 destruct (ExDivFinal.writeback _ _ _ _ _ B L J Done)
   as (u & older & A & Win & Tag & E & Data & _).
 exists u,older. refine (conj A (conj Win (conj Tag (conj E (conj Data _))))).
 intros s Legal Inputs. exact (eq_trans E (sampled _ _ _ _ _ Legal Inputs)).
Qed.
End ExDivAgreement.
