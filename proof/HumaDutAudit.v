From Coq Require Import List ZArith.
From Pfv Require Import Lang.Syntax.
From HumaDut Require Import HumaRTLIL HumaCircuit.
From Huma Require Import HumaDutDecode.
From Huma Require Import HumaDutPages0 HumaDutPages1 HumaDutPages2 HumaDutPages3 HumaDutPages4 HumaDutPages5 HumaDutPages6 HumaDutPages7.
Import ListNotations.

(* Check individual pages without ever materializing the whole module
   in one kernel term. A nonempty decoded circuit is distinct from an
   inhabited legal trace or correctness of any of its properties. *)
Theorem dut_has_native_module : exists m, generated_module = Some m.
Proof.
  unfold generated_module. apply decode_sound.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - unfold cells. repeat rewrite forallb_app.
    rewrite pages_0_decode, pages_1_decode, pages_2_decode, pages_3_decode,
            pages_4_decode, pages_5_decode, pages_6_decode, pages_7_decode.
    reflexivity.
  - discriminate.
Qed.

Definition is_check_port (p : Z * Z) :=
  existsb (fun q => (Z.eqb (fst p) (fst q) && Z.eqb (snd p) (snd q))%bool) assert_ports.

Theorem checker_ports_recorded :
    length checker_ports = 71%nat /\
    forallb (fun group => Nat.eqb (length group) 1) checker_ports = true /\
    forallb is_check_port (List.concat checker_ports) = true.
Proof. vm_compute. repeat split. Qed.

Theorem checker_port_present i group pair :
    nth_error checker_ports i = Some group ->
    In pair group -> In pair assert_ports.
Proof.
  intros H Hpair.
  pose proof (proj2 (proj2 checker_ports_recorded)) as Hc.
  apply forallb_forall with (x:=pair) in Hc.
  - unfold is_check_port in Hc.
    apply existsb_exists in Hc as [[g v] [Hin Heq]].
    apply Bool.andb_true_iff in Heq as [E F].
    destruct pair. apply Z.eqb_eq in E. apply Z.eqb_eq in F.
    cbn in E, F. subst. exact Hin.
  - apply in_concat. exists group. split; [eapply nth_error_In; eauto | exact Hpair].
Qed.
