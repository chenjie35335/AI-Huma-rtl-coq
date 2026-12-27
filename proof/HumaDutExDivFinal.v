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
Module ExDivFinal.
Import ExDiv ExDivSign ExDivTrans ExDivTrace ExDivRoute ExDivBus.
Definition selected b := b=ifc0 \/ b=ifc1.
Definition ref_selected ref u :=
 let v:=ExDivRef.ref_pair ref (DC.signed u) in
 if DC.rem_op u then fst v else snd v.
(* The reference may be sampled later, e.g. at retirement. Operand matching
   is explicit and does not assume equality of either result or tag. *)
Definition ref_inputs ref u :=
 DC.lhs u = ExDivRef.x ref /\ DC.rhs u = ExDivRef.y ref.
Definition exceptional u := DC.rhs u = 0 \/
 (DC.signed u=true /\ DC.lhs u=Divider.high /\ DC.rhs u=Divider.radix-1).
Lemma selected_reference d ref u :
 observed d ref -> ref_inputs ref u -> exceptional u ->
 DC.expected u = ref_selected ref u.
Proof.
 intros H [X Y] Cases.
 assert (A:ExDivRef.ref_pair ref (DC.signed u) =
           Divider.compute (DC.signed u) (ExDivRef.x ref) (ExDivRef.y ref)).
 { destruct Cases as [Z0|[S [L R]]].
   - apply (proj2 (ExDivRef.div_zero d ref H _ ltac:(congruence))).
   - rewrite S. exact (proj2 (ExDivRef.div_overflow d ref H ltac:(congruence) ltac:(congruence))). }
 rewrite Divider.division_refines in A
   by (exact (proj1 (ExDivRef.bx d ref H)) || exact (proj1 (ExDivRef.by0 d ref H))).
 unfold DC.expected,ref_selected. rewrite A,X,Y;reflexivity.
Qed.
Theorem writeback b init env snapshots j :
 selected b -> DutTrace.legal init env snapshots (S j) -> (0<j)%nat ->
 let z:=unit_inst b in let frame:=st snapshots j in let w:=bus_port b in
 sel frame (done (ctl z))=true ->
 exists u older, log env snapshots z j = u::older /\
   word frame (id (winner (ctl z))) = 1 /\ selected_tag frame w=DC.destination u /\
   word frame (out_key b)=DC.expected u /\
   (permit frame w=true -> snd (DC.destination u)=true ->
     In (DC.expected u) (ArbResults.results frame (snd (fst (DC.destination u))))) /\
   (forall d ref, observed d ref -> ref_inputs ref u -> exceptional u ->
      word frame (out_key b)=ref_selected ref u).
Proof.
 intros Sel L J z frame w D.
 destruct (ExDivMode.full_width _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [F G].
 assert (I:checked b /\ only_rv32 env snapshots (unit_inst b) j).
 { destruct Sel as [->| ->]; [exact (conj port0_ok F)|exact (conj port1_ok G)]. }
 destruct (ExDivTrace.writeback b _ _ _ _ (proj1 I) L J (proj2 I) D)
   as (u & older & A & B & T & E & R).
 exists u,older. refine (conj A (conj B (conj T (conj E (conj R _))))).
 intros d ref H X Y. exact (eq_trans E (selected_reference _ _ _ H X Y)).
Qed.
End ExDivFinal.
