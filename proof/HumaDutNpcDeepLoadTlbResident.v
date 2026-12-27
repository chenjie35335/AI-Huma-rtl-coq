From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutArbBus.

From Huma Require Import HumaDutNpcBankCheck HumaDutResultCheck HumaDutReclaim HumaDutReadRoute
 HumaDutTrace.

From Huma Require Import HumaDutStqWrite HumaDutPtwNextDWrite.

From Huma Require Import HumaDutNpcDeepStaTlbWrite HumaDutStq.

From Huma Require Import HumaDutNpcDeepLoadTlbOne HumaDutNpcDeepLoadTlbCache
 HumaDutNpcDeepStaTlbBitmap HumaDutNpcDeepStaTlbHistory HumaDutNpcDeepStaTlbMode
 HumaDutNpcDeepLoadTlbPort HumaDutNpcDeepLoadTlbChannel HumaDutNpcDeepLoadTlbLane
 HumaDutNpcDeepLoadTlbSv32 HumaDutPtwNextDport HumaDutPtwNextAligned.
Module NpcDeepLoadTlbResident.
Import NpcDeepLoadTlbOne NpcBankCheck.
Definition request i q:=match ArbBus.field (bits i) q 1 with
 | Some (Some t)=>L (Bus.key t) (Bus.page t) (Bus.index t) | _=>L 0 0 0 end.
Definition relative i q:=(nth i [516;745;943;1142]%nat 0%nat+Z.to_nat q)%nat.
Definition pg i q:=if Nat.ltb (relative i q) 973 then 568%nat else 569%nat.
Definition offset i q:=if Nat.ltb (relative i q) 973 then relative i q else (relative i q-973)%nat.
Definition line f i q:=match f (pg i q) (offset i q) with
 | Some e => L (RV.lhs e) (pg i q) (offset i q) | None=>L 0 0 0 end.
Definition bitmap:=L 236228 849 256.
Definition eval f i q:= let x:=request i q in
 (if field_eq (ArbBus.field (bits i) q 1) (Some (Some (Tap (id x) 1 None (ReadZero.page x) (idx x)))) then true else false) &&
 widthb f (line f i q) 1 && drive f x 1 (la (tap_expr 1 (t bitmap 64 q)) (op (line f i q))).
Definition test f i n:=eval f i (Z.of_nat n).
Definition rows f i:=forallb (test f i) (seq 0 64).
Definition db:=Eval vm_compute in map (fun n=>(Nat.leb 568 n && Nat.leb n 571)%bool) (seq 0 572).
Lemma all:forallb (rows (ResultCheck.cache db)) (seq 0 4)=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque line request.
Lemma checked_at m i q:eval (ResultCheck.cache m) i q=true ->
 let x:=request i q in
 ArbBus.field (bits i) q 1=Some (Some (Tap (id x) 1 None (ReadZero.page x) (idx x))) /\
 exists l,atwidth l 1 /\ drives x 1 (la (tap_expr 1 (t bitmap 64 q)) (op l)).
Proof.
 unfold eval. intro T. cbv zeta in T|-*. apply andb_prop in T as [E D]. apply andb_prop in E as [J W].
 destruct (field_eq (ArbBus.field (bits i) q 1) _) as [P|];try discriminate.
 split;[exact P|]. eexists. exact (conj (width_ok _ _ _ W) (drive_ok _ _ _ _ D)).
Qed.
Local Opaque eval.
Lemma current d st i q:observed d st -> (i<4)%nat -> 0<=q<64 ->
 chosen st i q=true -> NpcDeepStaTlbBitmap.present st q=true.
Proof.
 intros H I Q C.
 pose proof (proj1 (forallb_forall _ _) all i (proj2 (in_seq 4 0 i) ltac:(lia))) as A.
 pose proof (proj1 (forallb_forall _ _) A (Z.to_nat q) (proj2 (in_seq 64 0 (Z.to_nat q)) ltac:(lia))) as B.
 unfold test in B. rewrite Z2Nat.id in B by lia. destruct (checked_at _ _ _ B) as [B0 [l [F R]]].
 pose proof (proj1 (forallb_forall _ _) NpcDeepLoadTlbOne.checked i (proj2 (in_seq 4 0 i) ltac:(lia))) as G.
 unfold NpcDeepLoadTlbOne.check in G. rewrite !andb_true_iff,Z.eqb_eq in G. destruct G as [[[[G W] _] _] _].
 change ((bitSlice (word st (id(out i))) q (q+1)=?1)=true) in C.
 rewrite Reclaim.extract,(data _ _ _ H I),Z.land_spec in C by lia. apply andb_prop in C as [C _].
 pose proof (ArbBus.slice d st (bits i) q 1 _ H (bus_ok _ _ G) ltac:(lia) ltac:(lia) ltac:(lia) B0) as J.
 rewrite <-Reclaim.extract in C by lia. unfold StqWrite.cut in J. rewrite J in C.
 change (flag st (id(request i q))=true) in C.
 assert (P:proper 1 (t bitmap 64 q)).
 { split;[vm_compute;auto|]. change (0<=q /\ q+1<=64 /\ 64<2^32);lia. }
 destruct (good_tap _ _ H 1 _ ltac:(lia) P) as [X Y]. destruct (bool1 _ X) as [b E]. rewrite E in Y.
 pose proof (ReadRoute.bit_value _ _ _ _ (ReadZero.logical _ _ H _ _ _ b _ R Y (tap_bit _ _ H _ _ _ F))) as K.
 rewrite K in C. destruct b;[|discriminate C]. unfold NpcDeepStaTlbBitmap.present.
 rewrite <-Reclaim.extract by lia. change ((pick st 1 (t bitmap 64 q)=?1)=true). now rewrite E.
Qed.

Import NpcDeepLoadTlbChannel NpcDeepLoadTlbLane.
Theorem snapshot init env s j i:DutTrace.legal init env s j -> (0<j)%nat -> (i<4)%nat ->
 let st:=fst(s j) in
 NpcDeepLoadTlbLane.valid st (path_at i) -> NpcDeepStaTlbMode.direct st=false ->
 NpcDeepLoadTlbPort.cached st i=true -> flag st (id(PtwDport.bypass(channel i)))=false ->
 exists q u,0<=q<64 /\ PtwDWrite.last_write s j q u /\ DutTrace.signal (env u) 2 1 1 /\
 bitSlice (word st (NpcDeepLoadTlbSv32.xlat i)) 28 29=NpcDeepStaTlbWrite.level_in (fst(s u)) /\
 bitSlice (word st (NpcDeepLoadTlbSv32.xlat i)) 8 28=NpcDeepStaTlbWrite.page_in (fst(s u)) /\
 record st i=PtwAligned.packet (fst(s u)) false.
Proof.
 intros L J I st V M K B. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (NpcDeepLoadTlbCache.table_hit _ _ i H U I V M K B) as (q&Q&C&A&D&R).
 destruct (NpcDeepStaTlbHistory.synchronized _ _ _ _ _ L J Q (current _ _ _ _ H I Q C)) as (u&W&Z0&X&Y&T).
 exists q,u. exact (conj Q (conj W (conj Z0 (conj (eq_trans A X) (conj (eq_trans D Y) (eq_trans R T)))))).
Qed.
End NpcDeepLoadTlbResident.
