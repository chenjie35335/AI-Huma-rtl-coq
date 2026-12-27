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
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus HumaDutSlots
  HumaDutSlotsBank0 HumaDutPack HumaDutSelect HumaDutCapture HumaDutCapture0
  HumaDutPc HumaDutDest.
Import Frame NativeStore Bus Capture PhysicalPc.
From Huma Require Import HumaDutNpc HumaDutPriority HumaDutEdge HumaDutEdgeRetire.
Import Npc.
From Huma Require Import HumaDutCsrEvent HumaDutLoadCore.
From Huma Require Import HumaDutNpcFault HumaDutNpcEvent.
Import LoadLogic.
From Huma Require Import HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadHistory
  HumaDutLdClass HumaDutNpcFetch HumaDutReadRoute.
From Huma Require Import HumaDutSeqDecode HumaDutSeqFetch HumaDutFetchLine.
From Huma Require Import HumaDutSeqCompare.
From Huma Require Import HumaDutSeqBranches HumaDutSeqFault HumaDutReadTree.
From Huma Require Import HumaDutSeqTotal HumaDutUValue.
Import SeqCompare.
From Huma Require Import HumaDutStq HumaDutCsrIrq.
From Huma Require Import HumaDutNpcNextCond HumaDutNpcNextMux.
From Huma Require Import HumaDutArbBus HumaDutExMulMask HumaDutStqWrite HumaDutNpcNextBru.
From Huma Require Import HumaDutNpcNextPacket HumaDutReadZero HumaDutWbRob HumaDutWbRobLine HumaDutWbRobDecode.
From Huma Require Import HumaDutNpcNextPort HumaDutPrfEdge HumaDutRobDoneIndex.
From Huma Require Import HumaDutNpcNextStage.
From Huma Require Import HumaDutNpcNextCapture.
From Huma Require Import HumaDutResult HumaDutResultCheck.
Module NpcBankCheck.
Import ReadZero NpcNextPort NpcNextStage NpcNextCapture.
Definition loc f k p i w := ResultCheck.atw_b f (Result.P k p i) w.
Definition widthb f l := loc f (id l) (ReadZero.page l) (idx l).
Definition drive f l := ResultCheck.drives_b f (Result.P (id l) (ReadZero.page l) (idx l)).
Lemma width_ok m l w : widthb (ResultCheck.cache m) l w=true -> atwidth l w.
Proof. apply ResultCheck.atw_ok. Qed.
Lemma drive_ok m l w e : drive (ResultCheck.cache m) l w e=true -> drives l w e.
Proof. apply ResultCheck.drives_ok. Qed.
Definition inputb l :=
  match row_at inputs (ReadZero.page l) (idx l) with
  | Some (RV.Eqn k _ _ None _) => k =? id l
  | _ => false end.
Lemma input_ok l : inputb l=true -> input_at (id l) (ReadZero.page l) (idx l).
Proof.
  unfold inputb,input_at. destruct (row_at _ _ _) as [[j u b [a|] y]|];try discriminate.
  now rewrite Z.eqb_eq.
Qed.
Definition muxb f k g x y := drive f k 32 (VExprCond (op g) (op x) (op y)).
Definition wiring_b f l n s prev :=
  drive f (WbRobLine.cmp (line s)) 1 (WbRobLine.expr (port l) n) &&
  drive f (pulse s) 1 (la (op (WbRob.completion (port l))) (op (WbRobLine.cmp (line s)))) &&
  muxb f (choice s) (branch l) (data l) prev &&
  muxb f (gated s) (pulse s) (choice s) (fill s) &&
  inputb (fill s) &&
  muxb f (out s) (pulse s) (gated s) prev.
Lemma wire_ok m l n s prev : wiring_b (ResultCheck.cache m) l n s prev=true -> wired l n s prev.
Proof.
  unfold wiring_b,muxb. rewrite !andb_true_iff. intros [[[[[A B] C] D] E] F].
  exact (conj (conj (drive_ok _ _ _ _ A) (drive_ok _ _ _ _ B))
    (conj (drive_ok _ _ _ _ C) (conj (drive_ok _ _ _ _ D)
      (conj (input_ok _ E) (drive_ok _ _ _ _ F))))).
Qed.
Definition properb f w t :=
  loc f (key t) (Bus.page t) (index t) (size t) &&
  match offset t with
  | None => size t =? w
  | Some o => (0 <=? o) && (o+w <=? size t) && (size t <? 2^32)
  end.
Lemma proper_ok m w t : properb (ResultCheck.cache m) w t=true -> proper w t.
Proof.
  unfold properb,proper,loc. rewrite andb_true_iff. intros [A B].
  split;[exact (ResultCheck.atw_ok _ _ _ A)|].
  destruct (offset t);rewrite ?andb_true_iff,?Z.leb_le,?Z.ltb_lt,?Z.eqb_eq in B;tauto.
Qed.
Fixpoint busb f b :=
  match b with
  | ArbBus.Zero n => 0 <? n
  | ArbBus.Wire n t => (0 <? n) && properb f n t
  | ArbBus.Cat l r => busb f l && busb f r && (0 <? ArbBus.width l) &&
      (0 <? ArbBus.width r) && (ArbBus.width r <? 2^32)
  end.
Lemma bus_ok m b : busb (ResultCheck.cache m) b=true -> ArbBus.valid b.
Proof.
  induction b as [n|n x|l A r B];cbn [busb ArbBus.valid];rewrite ?andb_true_iff,?Z.ltb_lt.
  - auto.
  - intros [C D]. exact (conj C (proper_ok _ _ _ D)).
  - intros [[[[C D] E] F] G]. auto 6.
Qed.
Definition field_eq (x y:option (option tap)) : {x=y}+{x<>y}.
Proof. repeat decide equality. Defined.
Definition latch_b (f:ResultCheck.lookup_fn) r :=
  match f (ReadZero.page (ff r)) (idx (ff r)) with
  | Some (RV.Eqn j u true None e) =>
      (j =? id (ff r)) && (u =? 32) &&
      ResultCheck.same e (RV.resize 32 (tap_expr 32 (field r)))
  | _ => false end.
Lemma latch_ok m r : latch_b (ResultCheck.cache m) r=true ->
  row_at cells (ReadZero.page (ff r)) (idx (ff r)) =
    Some (RV.Eqn (id (ff r)) 32 true None (RV.resize 32 (tap_expr 32 (field r)))).
Proof.
  unfold latch_b. rewrite ResultCheck.cache_ok.
  destruct (row_at _ _ _) as [[j u [] [a|] y]|];try discriminate.
  rewrite !andb_true_iff,!Z.eqb_eq. intros [[-> ->] X].
  now rewrite (ResultCheck.sound _ _ X).
Qed.
Definition test_entry f n r :=
  let b:=branches r in
  widthb f (low b) 32 &&
  wiring_b f false (Z.of_nat n) (first b) (low b) &&
  wiring_b f true (Z.of_nat n) (last b) (out (first b)) &&
  (ArbBus.width (bundle r) =? 146) && busb f (bundle r) &&
  (if field_eq (ArbBus.field (bundle r) 114 32) (Some (Some (whole (source r))))
   then true else false) &&
  widthb f (alloc r) 1 && widthb f (fresh r) 146 &&
  drive f (next r) 146 (VExprCond (op (alloc r)) (op (fresh r)) (ArbBus.expr (bundle r))) &&
  drive f (latch r) 146 (keep 146 (op (next r))) &&
  (id (ff r) =? physical n) && latch_b f r.
Lemma entry_ok m n r : test_entry (ResultCheck.cache m) n r=true -> valid n r.
Proof.
  unfold test_entry. rewrite !andb_true_iff,!Z.eqb_eq.
  intros [[[[[[[[[[[A B] C] D] E] F] G] H] I] J] K] L].
  destruct (field_eq _ _) as [T|];try discriminate.
  exact (conj (conj (width_ok _ _ _ A) (conj (wire_ok _ _ _ _ _ B) (wire_ok _ _ _ _ _ C)))
    (conj D (conj (bus_ok _ _ E) (conj T (conj (width_ok _ _ _ G) (conj (width_ok _ _ _ H)
    (conj (drive_ok _ _ _ _ I) (conj (drive_ok _ _ _ _ J) (conj K (latch_ok _ _ L)))))))))).
Qed.
Fixpoint test_rows f ns rs :=
  match ns,rs with
  | [],[] => true
  | n::ns,r::rs => test_entry f n r && test_rows f ns rs
  | _,_ => false end.
Lemma cert m ns rs : test_rows (ResultCheck.cache m) ns rs=true -> Forall2 valid ns rs.
Proof.
  revert rs. induction ns;intros [|r rs];cbn [test_rows];try discriminate.
  - intros. constructor.
  - rewrite andb_true_iff. intros [A B]. constructor;[exact (entry_ok _ _ _ A)|now apply IHns].
Qed.
End NpcBankCheck.
