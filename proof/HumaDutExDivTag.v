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
From Huma Require Import HumaDivStep HumaDutExDivSign HumaDutStqWrite.
From Huma Require Import HumaDutExDivStep.
From Huma Require Import HumaDutExDivClock.
From Huma Require Import HumaDutExDivLoad.
Module ExDivTag.
Import ExDiv ExDivSign ExDivLoad.
Record latch := Latch { arg:link; choice:link; guard:link; filler:link; next:link }.
Record tags := Tags { index:latch; dest_reg:latch; write_en:latch }.
Definition wired c l w k :=
 atwidth l w /\ atwidth (arg k) w /\
 drives (choice k) w (VExprCond (op (accept c)) (op (arg k)) (op l)) /\
 input_at (id (filler k)) (page (filler k)) (idx (filler k)) /\
 drives (guard k) w (VExprCond (node 2) (op (choice k)) (op (filler k))) /\
 drives (next k) w (keep w (op (guard k))) /\ saves l w (next k).
Definition valid c p k := atwidth (accept c) 1 /\
 wired c (rob p) 7 (index k) /\ wired c (dest p) 7 (dest_reg k) /\ wired c (we p) 1 (write_en k).
Definition tag st k := (word st (id (arg (index k))),word st (id (arg (dest_reg k))),sel st (arg (write_en k))).
Definition request st i k := DC.Req (src st (left i)) (src st (right i))
 (mode st i) (want_rem st i) (tag st k).
Definition tags0 := Tags
 (Latch (L 236723 849 751) (L 323956 325 138) (L 323958 329 406) (L 379716 7 1370) (L 323961 333 400))
 (Latch (L 236706 849 734) (L 323954 325 137) (L 323955 329 405) (L 379715 7 1369) (L 323960 333 399))
 (Latch (L 236705 849 733) (L 323951 325 136) (L 323953 329 404) (L 379714 7 1368) (L 323959 333 398)).
Lemma checked0 : valid lane0 path0 tags0.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Definition tags1 := Tags
 (Latch (L 236839 849 867) (L 323896 325 161) (L 323897 329 427) (L 379707 7 1361) (L 323900 334 6))
 (Latch (L 236822 849 850) (L 323894 325 160) (L 323895 329 426) (L 379706 7 1360) (L 323899 334 5))
 (Latch (L 236821 849 849) (L 323892 325 159) (L 323893 329 425) (L 379705 7 1359) (L 323898 334 4)).
Lemma checked1 : valid lane1 path1 tags1.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Section Circuit.
Variables d st after:State.
Hypotheses (H:observed d st) (U:DutEdge.updates d st after) (R:routed d st) (Reset:rd d st 2=value 1 1).
Lemma capture c l w k : atwidth (accept c) 1 -> wired c l w k -> 0<w ->
 word after (id l) = if sel st (accept c) then word st (id (arg k)) else word st (id l).
Proof.
 intros A (L & I & M & F & P & X & Y) W.
 destruct (mux _ _ H _ _ _ _ _ _ _ _ _ _ M W (tap_bit _ _ H _ _ _ A)
    (PhysicalPc.get _ _ H _ _ _ _ I) (PhysicalPc.get _ _ H _ _ _ _ L)) as [B V].
 pose proof (Select.mux_value d st H _ _ _ _ _ _ _ _ P W B Reset V (R _ _ _ F)) as G.
 exact (capture_reset d st H after true _ _ _ _ _ U Reset Y X W B G).
Qed.
Theorem tags_capture c p k : valid c p k ->
 DC.dest (saved after p) = if sel st (accept c) then tag st k else DC.dest (saved st p).
Proof.
 intros (A & T & D & E). unfold saved,tag. cbn [DC.dest].
 unfold value32,sel,flag. rewrite (capture _ _ _ _ A T ltac:(lia)),
  (capture _ _ _ _ A D ltac:(lia)),(capture _ _ _ _ A E ltac:(lia)).
 unfold sel,flag. destruct (_ =? _);reflexivity.
Qed.
End Circuit.
End ExDivTag.
