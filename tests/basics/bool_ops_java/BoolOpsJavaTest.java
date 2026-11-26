// Copyright 2025 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.

/** Java driver for the [bool_ops_java] extraction unit. */
public final class BoolOpsJavaTest {
  private static int testStatus = 0;

  private static void aSsErT(boolean condition, String message, int line) {
    if (!condition) {
      System.out.println(
          "Error BoolOpsJavaTest.java(" + line + "): " + message + "    (failed)");
      if (0 <= testStatus && testStatus <= 100) {
        ++testStatus;
      }
    }
  }

  private static void assertTrue(boolean condition, String message, int line) {
    aSsErT(condition, message, line);
  }

  private static void assertFalse(boolean condition, String message, int line) {
    aSsErT(!condition, message, line);
  }

  public static void main(String[] args) {
    bool_ops_java.CraneTestsBasics_bool_ops_java_BoolOpsJava.BoolOpsJava b =
        null; // all members are static; this reference is only a spelling aid

    // Test negation
    assertFalse(
        bool_ops_java.CraneTestsBasics_bool_ops_java_BoolOpsJava.BoolOpsJava.test_neg_t,
        "test_neg_t", 32);
    assertTrue(
        bool_ops_java.CraneTestsBasics_bool_ops_java_BoolOpsJava.BoolOpsJava.test_neg_f,
        "test_neg_f", 35);

    // Test and
    assertTrue(
        bool_ops_java.CraneTestsBasics_bool_ops_java_BoolOpsJava.BoolOpsJava.test_and_tt,
        "test_and_tt", 39);
    assertFalse(
        bool_ops_java.CraneTestsBasics_bool_ops_java_BoolOpsJava.BoolOpsJava.test_and_tf,
        "test_and_tf", 42);

    // Test or
    assertFalse(
        bool_ops_java.CraneTestsBasics_bool_ops_java_BoolOpsJava.BoolOpsJava.test_or_ff,
        "test_or_ff", 46);
    assertTrue(
        bool_ops_java.CraneTestsBasics_bool_ops_java_BoolOpsJava.BoolOpsJava.test_or_ft,
        "test_or_ft", 49);

    // Test xor
    assertFalse(
        bool_ops_java.CraneTestsBasics_bool_ops_java_BoolOpsJava.BoolOpsJava.test_xor_tt,
        "test_xor_tt", 53);
    assertTrue(
        bool_ops_java.CraneTestsBasics_bool_ops_java_BoolOpsJava.BoolOpsJava.test_xor_tf,
        "test_xor_tf", 56);

    // Test if
    assertTrue(
        bool_ops_java.CraneTestsBasics_bool_ops_java_BoolOpsJava.BoolOpsJava.test_if_t == 5L,
        "test_if_t", 60);
    assertTrue(
        bool_ops_java.CraneTestsBasics_bool_ops_java_BoolOpsJava.BoolOpsJava.test_if_f == 3L,
        "test_if_f", 63);

    // Test complex boolean expression
    assertFalse(
        bool_ops_java.CraneTestsBasics_bool_ops_java_BoolOpsJava.BoolOpsJava.test_complex,
        "test_complex", 67);

    // Test comparisons
    assertTrue(
        bool_ops_java.CraneTestsBasics_bool_ops_java_BoolOpsJava.BoolOpsJava.test_eq_tt,
        "test_eq_tt", 71);
    assertFalse(
        bool_ops_java.CraneTestsBasics_bool_ops_java_BoolOpsJava.BoolOpsJava.test_eq_tf,
        "test_eq_tf", 74);
    assertTrue(
        bool_ops_java.CraneTestsBasics_bool_ops_java_BoolOpsJava.BoolOpsJava.test_lt,
        "test_lt", 77);

    if (testStatus != 0) {
      System.exit(1);
    }
  }
}

