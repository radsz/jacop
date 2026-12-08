/*
 * FznText.java
 * This file is part of JaCoP.
 * <p>
 * JaCoP is a Java Constraint Programming solver.
 * <p>
 * Copyright (C) 2000-2026 Krzysztof Kuchcinski and Radoslaw Szymanek
 * <p>
 * This program is free software: you can redistribute it and/or modify
 * it under the terms of the GNU Affero General Public License as published by
 * the Free Software Foundation, either version 3 of the License, or
 * (at your option) any later version.
 * <p>
 * This program is distributed in the hope that it will be useful,
 * but WITHOUT ANY WARRANTY; without even the implied warranty of
 * MERCHANTABILITY or FITNESS FOR A PARTICULAR PURPOSE.  See the
 * GNU Affero General Public License for more details.
 * <p>
 * Notwithstanding any other provision of this License, the copyright
 * owners of this work supplement the terms of this License with terms
 * prohibiting misrepresentation of the origin of this work and requiring
 * that modified versions of this work be marked in reasonable ways as
 * different from the original version. This supplement of the license
 * terms is in accordance with Section 7 of GNU Affero General Public
 * License version 3.
 * <p>
 * You should have received a copy of the GNU Affero General Public License
 * along with this program.  If not, see http://www.gnu.org/licenses/.
 */

package org.jacop.fz;

import java.util.ArrayList;
import java.util.List;

/**
 * Reads the text of a FlatZinc model as the parser's lexer does, for the front-end code that looks
 * at the text before the model is parsed: a comment runs from a {@code %} outside a string literal
 * to the end of its line (a line feed or a carriage return), and a string literal runs from a
 * double quote to the next one on its line, so a {@code %} or {@code ;} in a string literal neither
 * starts a comment nor ends an item.
 *
 * @author Radoslaw Szymanek
 * @version 5.0
 */
final class FznText {

  private FznText() {}

  /**
   * Returns the position of the last occurrence of a word as a token of its own: outside comments
   * and string literals, and not part of a longer identifier or number.
   *
   * @param text the text of a model, or of a part of it that starts outside a comment and a string
   * @param word the word, a keyword or an identifier
   * @return its position, or -1
   */
  static int lastWord(CharSequence text, String word) {
    int last = -1;
    int n = text.length();
    int i = 0;
    while (i < n) {
      char ch = text.charAt(i);
      if (ch == '%') {
        i = lineEnd(text, i);
      } else if (ch == '"') {
        i = stringEnd(text, i);
      } else if (isWordChar(ch)) {
        int start = i;
        while (i < n && isWordChar(text.charAt(i))) {
          i++;
        }
        if (i - start == word.length() && word.contentEquals(text.subSequence(start, i))) {
          last = start;
        }
      } else {
        i++;
      }
    }
    return last;
  }

  /**
   * Returns the items of a model: the text between the semicolons that end them, without comments
   * (each replaced by its line end) and without the semicolon, stripped of white space at both
   * ends. Text after the last semicolon is an item too unless it is empty.
   *
   * @param text the text of a model
   * @return its items, in order
   */
  static List<String> items(String text) {
    List<String> items = new ArrayList<>();
    StringBuilder item = new StringBuilder();
    int n = text.length();
    int i = 0;
    while (i < n) {
      char ch = text.charAt(i);
      if (ch == '%') {
        i = lineEnd(text, i);
        item.append('\n');
      } else if (ch == '"') {
        int end = stringEnd(text, i);
        item.append(text, i, end);
        i = end;
      } else if (ch == ';') {
        items.add(item.toString().strip());
        item.setLength(0);
        i++;
      } else {
        item.append(ch);
        i++;
      }
    }
    String last = item.toString().strip();
    if (!last.isEmpty()) {
      items.add(last);
    }
    return items;
  }

  /**
   * Whether an item starts with a word as a token of its own, such as the keyword that names the
   * kind of the item.
   *
   * @param item an item, as {@link #items(String)} gives it
   * @param word the word
   * @return true when the item starts with the word, not followed by a letter, digit or underscore
   */
  static boolean startsWith(String item, String word) {
    return item.startsWith(word)
        && (item.length() == word.length() || !isWordChar(item.charAt(word.length())));
  }

  // the position after the comment that starts at i, at its line end
  private static int lineEnd(CharSequence text, int i) {
    int n = text.length();
    while (i < n && text.charAt(i) != '\n' && text.charAt(i) != '\r') {
      i++;
    }
    return i;
  }

  // the position after the string literal that starts at i; one without its closing quote ends
  // at its line end, where the parser reports it
  private static int stringEnd(CharSequence text, int i) {
    int n = text.length();
    i++;
    while (i < n) {
      char ch = text.charAt(i);
      if (ch == '"') {
        return i + 1;
      }
      if (ch == '\n' || ch == '\r' || ch == '\f') {
        return i;
      }
      i++;
    }
    return i;
  }

  private static boolean isWordChar(char ch) {
    return ch >= 'a' && ch <= 'z' || ch >= 'A' && ch <= 'Z' || ch >= '0' && ch <= '9' || ch == '_';
  }
}
